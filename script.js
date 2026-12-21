const t = (k, p) => (window.hakarunI18n ? window.hakarunI18n.t(k, p) : k);
const $ = id => document.getElementById(id);

// HTML要素を取得
const importButton = $("import"), imageInput = $("imageInput"), canvas = $("canvas");
const workspace = $("workspace"), fieldImage = $("fieldImage"), drawingLayer = $("drawingLayer");
const segmentButton = $("segment"), arcButton = $("arc"), drawBtn = $("draw"), eraseBtn = $("erase");
const undoBtn = $("undo"), doBtn = $("do"), confirmBtn = $("confirmPath"), scaleBtn = $("defineScale");
const cancelBtn = $("cancelDraw"), newBtn = $("newPath"), radiusInput = $("radius"), rUnit = $("rUnit"), arcDirBtn = $("arcDir");
const menu = $("menu"), pathList = $("pathList"), msgBox = $("msg");

// 画像の表示状態
let scale = 1, posX = 0, posY = 0, currentImage = null;

// 15色パレット
const palette = ["#ff3333", "#ff8c1a", "#ffe04a", "#a3ff5f", "#22c55e", "#14b8a6", "#00d4ff", "#3b82f6",
    "#6366f1", "#a855f7", "#ff66cc", "#f43f5e", "#a16207", "#e5e7eb", "#94a3b8"];

// 設定
const UN = { mm: { k: 10, d: 1 }, cm: { k: 1, d: 2 }, m: { k: 0.01, d: 3 } };
const TS = [9, 10.5, 12, 14, 17], LW = [1, 1.5, 2, 3, 4];
let cfg = { len: true, ang: true, rad: true, cang: true, text: 3, line: 3, unit: "cm", theme: "dark" };
try { Object.assign(cfg, JSON.parse(localStorage.getItem("hakarun.cfg") || "{}")); } catch (_) { }

// 状態
let paths = [];                       // 確定したpath {name,color,segs}
let active = false, editing = null;   // 作図モード / 再編集中のpath
let mode = "draw", tool = "segment";
let draft = { segs: [], tail: null }; // 作図中の線と、次の線の始点(tail)
let arcC = null, cursor = null;       // 円弧の中心 / カーソル位置
let arcCW = true;                     // 円弧の向き(true: CW / false: CCW)
let shiftDown = false;                // Shiftキー押下状態(直前の線/円弧に対する平行/垂直・円弧の接線スナップ用)
let ctrlDown = false;                 // Ctrlキー押下状態(絶対的な水平/垂直・円弧の絶対角度スナップ用)
let undoS = [], redoS = [];
let erasing = false, dragSnap = false;
let spaceDown = false, panMoved = false, snapHit = null, initSegs = "[]", gU = [], gR = [];
let fit = 1, ox = 0, oy = 0, nw = 0, nh = 0, imgName = "", imgBlob = null, dirty = false;
let pxPerCm = 0, scaleMode = false, scalePts = [];

// 画像と描画レイヤーの表示状態を更新
function updateImage() {
    layout(); clampPan();
    workspace.style.transform = `translate(${posX}px, ${posY}px) scale(${scale})`;
    render();
}

// メッセージ表示
let mt;
function msg(t, ms = 2500) {
    msgBox.textContent = t;
    msgBox.classList.add("show");
    clearTimeout(mt);
    if (ms) mt = setTimeout(() => msgBox.classList.remove("show"), ms);
}

// ---------- 幾何 ----------
const D = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
const mod = x => ((x % (2 * Math.PI)) + 2 * Math.PI) % (2 * Math.PI);
const fmtLen = px => {
    if (!pxPerCm) return px.toFixed(1) + " px";
    const v = px / pxPerCm * UN[cfg.unit].k;
    return (cfg.unit === "mm" ? String(Math.round(v)) : v.toFixed(UN[cfg.unit].d)) + " " + cfg.unit;
};
const rpx = () => { const v = parseFloat(radiusInput.value) || 1; return pxPerCm ? v / UN[cfg.unit].k * pxPerCm : v; };

function local(e) {
    const r = workspace.getBoundingClientRect();
    return { x: ((e.clientX - r.left) / scale - ox) / fit, y: ((e.clientY - r.top) / scale - oy) / fit };
}

function pts(s, n = 48) {
    if (s.type === "line") return [s.a, s.b];
    const o = [];
    for (let i = 0; i <= n; i++) {
        const t = s.a0 + (s.a1 - s.a0) * i / n;
        o.push({ x: s.c.x + s.r * Math.cos(t), y: s.c.y + s.r * Math.sin(t) });
    }
    return o;
}

function startTangent(s) {
    if (s.type === "line") { const d = D(s.a, s.b) || 1; return { x: (s.b.x - s.a.x) / d, y: (s.b.y - s.a.y) / d }; }
    const t = s.a0;
    return s.inc ? { x: -Math.sin(t), y: Math.cos(t) } : { x: Math.sin(t), y: -Math.cos(t) };
}

function endTangent(s) {
    if (s.type === "line") { const d = D(s.a, s.b) || 1; return { x: (s.b.x - s.a.x) / d, y: (s.b.y - s.a.y) / d }; }
    const t = s.a1;
    return s.inc ? { x: -Math.sin(t), y: Math.cos(t) } : { x: Math.sin(t), y: -Math.cos(t) };
}

// 直前の線の終点で接し、カーソル位置を通る円の中心と半径を動的に計算
function tangentCircle(cur) {
    const t = endTangent(draft.segs[draft.segs.length - 1]), tl = draft.tail;
    const dx = cur.x - tl.x, dy = cur.y - tl.y;
    const nx = -t.y, ny = t.x; // 終点の法線ベクトル
    const dN = dx * nx + dy * ny;
    const d2 = dx * dx + dy * dy;
    if (Math.abs(dN) < 1e-3 || d2 < 1e-3) {
        const r = rpx();
        const s = Math.sign(dN) || 1;
        return { c: { x: tl.x + nx * s * r, y: tl.y + ny * s * r }, r };
    }
    const rSigned = d2 / (2 * dN);
    const r = Math.abs(rSigned);
    return { c: { x: tl.x + nx * rSigned, y: tl.y + ny * rSigned }, r };
}
function centerFor(cur) {
    return tangentCircle(cur).c;
}

// segment描画時のスナップ処理
// Shift: 直前のセグメント・円弧に対して平行(水平)・垂直 / Ctrl: 絶対的に水平・垂直
function snapLineEnd(cur) {
    const tl = draft.tail;
    const dx = cur.x - tl.x, dy = cur.y - tl.y;
    const prev = draft.segs[draft.segs.length - 1];
    if (shiftDown && prev) {
        const t = endTangent(prev);
        const n = { x: -t.y, y: t.x };
        const projT = dx * t.x + dy * t.y;
        const projN = dx * n.x + dy * n.y;
        if (Math.abs(projT) >= Math.abs(projN)) {
            return { p: { x: tl.x + t.x * projT, y: tl.y + t.y * projT }, snapped: true };
        }
        return { p: { x: tl.x + n.x * projN, y: tl.y + n.y * projN }, snapped: false };
    }
    if (ctrlDown) {
        if (Math.abs(dx) >= Math.abs(dy)) return { p: { x: cur.x, y: tl.y }, snapped: false };
        return { p: { x: tl.x, y: cur.y }, snapped: false };
    }
    return { p: cur, snapped: false };
}

// arcの中心または終点をCtrl押下時に角度スナップ
// arcC が存在し、かつ相対スナップ(!arcC.free)でShift押下中にCtrlを同時押しした場合は中心角を15°刻みでスナップ
function snapArcPoint(cur, base, arcCtx) {
    const prev = draft.segs[draft.segs.length - 1];
    // 中心点指定中 (!arcCtx): Shift で直前の線に対して相対スナップ (接線/法線方向)
    if (!arcCtx && shiftDown && prev) {
        const dx = cur.x - base.x, dy = cur.y - base.y;
        const t = endTangent(prev);
        const n = { x: -t.y, y: t.x };
        const projT = dx * t.x + dy * t.y;
        const projN = dx * n.x + dy * n.y;
        if (Math.abs(projT) >= Math.abs(projN)) {
            return { x: base.x + t.x * projT, y: base.y + t.y * projT };
        }
        return { x: base.x + n.x * projN, y: base.y + n.y * projN };
    }
    // 終点指定中 (arcCtx): Shift で直前の線/始点方向に対する相対スナップ(segmentに近い操作感)
    if (arcCtx && shiftDown && draft.tail) {
        const refVec = prev ? endTangent(prev) : (() => {
            const vx = draft.tail.x - base.x, vy = draft.tail.y - base.y;
            const len = Math.hypot(vx, vy) || 1;
            return { x: -vy / len, y: vx / len };
        })();
        const nVec = { x: -refVec.y, y: refVec.x };
        const dx = cur.x - base.x, dy = cur.y - base.y;
        const projT = dx * refVec.x + dy * refVec.y;
        const projN = dx * nVec.x + dy * nVec.y;
        const snappedEnd = Math.abs(projT) >= Math.abs(projN)
            ? { x: base.x + refVec.x * projT, y: base.y + refVec.y * projT }
            : { x: base.x + nVec.x * projN, y: base.y + nVec.y * projN };
        if (!ctrlDown) return snappedEnd;
        // Shift + Ctrl 同時押し時は中心角を15°刻みでスナップ
        const a0 = Math.atan2(draft.tail.y - base.y, draft.tail.x - base.x);
        const r = D(draft.tail, base);
        const curA = Math.atan2(snappedEnd.y - base.y, snappedEnd.x - base.x);
        const step = Math.PI / 12;
        const a1 = a0 + Math.round((curA - a0) / step) * step;
        return { x: base.x + r * Math.cos(a1), y: base.y + r * Math.sin(a1) };
    }
    if (!ctrlDown) return cur;
    const dx = cur.x - base.x, dy = cur.y - base.y;
    if (Math.abs(dx) >= Math.abs(dy)) return { x: cur.x, y: base.y };
    return { x: base.x, y: cur.y };
}

// 円弧の進行方向(true: CW / false: CCW)。中心と始点の接線から決まる
function tangentInc(c, tail, t) {
    const a0 = Math.atan2(tail.y - c.y, tail.x - c.x);
    return (-Math.sin(a0) * t.x + Math.cos(a0) * t.y) > 0;
}

function arcSeg(c, r, tail, t, end, inc0, snapped = false) {
    const a0 = Math.atan2(tail.y - c.y, tail.x - c.x);
    const inc = inc0 !== undefined ? inc0 : tangentInc(c, tail, t);
    const a1r = Math.atan2(end.y - c.y, end.x - c.x);
    const d = inc ? mod(a1r - a0) : mod(a0 - a1r);
    const a1 = a0 + (inc ? d : -d);
    return { type: "arc", c, r, a0, a1, inc, snapped, a: tail, b: { x: c.x + r * Math.cos(a1), y: c.y + r * Math.sin(a1) } };
}

const rev = s => s.type === "line" ? { type: "line", a: s.b, b: s.a }
    : { ...s, a: s.b, b: s.a, a0: s.a1, a1: s.a0, inc: !s.inc };

function distSeg(p, a, b) {
    const dx = b.x - a.x, dy = b.y - a.y, l = dx * dx + dy * dy;
    const t = l ? Math.max(0, Math.min(1, ((p.x - a.x) * dx + (p.y - a.y) * dy) / l)) : 0;
    return Math.hypot(p.x - a.x - t * dx, p.y - a.y - t * dy);
}

function hit(p) {
    let best = -1, bd = 8 / (scale * fit);
    draft.segs.forEach((s, i) => {
        const q = pts(s);
        for (let k = 0; k < q.length - 1; k++) {
            const d = distSeg(p, q[k], q[k + 1]);
            if (d < bd) { bd = d; best = i; }
        }
    });
    return best;
}

// ---------- 描画 ----------
function preview() {
    if (!active || mode !== "draw" || !draft.tail || !cursor) return null;
    if (tool === "segment") {
        const { p, snapped } = snapLineEnd(cursor);
        return { type: "line", a: draft.tail, b: p, snapped };
    }
    if (tool === "arc" && arcC) {
        const endPt = snapArcPoint(cursor, arcC.c, arcC);
        return arcSeg(arcC.c, arcC.r, draft.tail, arcC.free ? null : endTangent(draft.segs[draft.segs.length - 1]), endPt, arcCW, !arcC.free);
    }
    return null;
}

function build(f, exp) {
    let h = "", back = "", topText = "";
    const lw = LW[cfg.line - 1], ts = TS[cfg.text - 1], aw = lw * 0.75;   // 補助線は本線の0.75倍
    const borderRatio = 0.45 + (cfg.line - 1) * 0.12; // 線の細さに合わせて縁取り太さも変化
    const poly = (s, c) => {
        const pstr = pts(s).map(q => q.x + "," + q.y).join(" ");
        return `<polyline points="${pstr}" fill="none" stroke="#000" stroke-width="${lw * (1 + borderRatio) * f}" stroke-linecap="round" stroke-linejoin="round"/>` +
               `<polyline points="${pstr}" fill="none" stroke="${c}" stroke-width="${lw * f}" stroke-linecap="round" stroke-linejoin="round"/>`;
    };
    const dot = (q, c, r = lw * 1.75) => `<circle cx="${q.x}" cy="${q.y}" r="${r * f}" fill="${c}" stroke="#fff" stroke-width="${lw * 0.6 * f}"/>`;
    const T = (x, y, t, col = "#fff") => `<text x="${x}" y="${y}" text-anchor="middle" dominant-baseline="middle" font-size="${TS[cfg.text - 1] * f}" font-weight="500" fill="${col}" stroke="#000" stroke-width="${ts * 0.17 * f}" stroke-linejoin="round" paint-order="stroke" font-family="sans-serif">${t}</text>`;
    // 角度の線: 白+黒縁取り(dash=true で点線)
    const P = (c0, r, a0, a1, dash) => {
        const q = [];
        for (let i = 0; i <= 40; i++) { const t = a0 + (a1 - a0) * i / 40; q.push((c0.x + r * Math.cos(t)) + "," + (c0.y + r * Math.sin(t))); }
        const pl = `points="${q.join(" ")}" fill="none"` + (dash ? ` stroke-dasharray="${5 * f} ${4 * f}"` : "");
        return `<polyline ${pl} stroke="#000" stroke-width="${aw * (1 + borderRatio) * f}"/><polyline ${pl} stroke="#fff" stroke-width="${aw * f}"/>`;
    };
    const L = (a, b, c) => `<line x1="${a.x}" y1="${a.y}" x2="${b.x}" y2="${b.y}" stroke="${c}" stroke-width="${aw * f}" stroke-dasharray="${5 * f} ${5 * f}"/>`;
    const deg = r => (r * 180 / Math.PI).toFixed(1) + "°";
    const at = (c0, r, a) => ({ x: c0.x + r * Math.cos(a), y: c0.y + r * Math.sin(a) });

    // 注記: 線・延長点線は背面(back)、文字は無条件で最前面(topText)
    const ALL = { len: true, ang: true, rad: true, cang: true };
    const annot = (v, c, fl) => {
        let o = "";
        v.forEach((s, i) => {
            if (s.type === "line") {
                if (fl.len) topText += T((s.a.x + s.b.x) / 2, (s.a.y + s.b.y) / 2 - 12 * f, fmtLen(D(s.a, s.b)));
            } else if (fl.rad || fl.cang) {
                const sw = s.a1 - s.a0, m = s.a0 + sw / 2, rr = Math.min(18 * f, s.r * 0.45);
                o += dot(s.c, c, lw * 1.5);
                if (fl.rad) {
                    back += L(s.c, s.a, c) + L(s.c, s.b, c);
                    topText += T((s.c.x + s.b.x) / 2, (s.c.y + s.b.y) / 2 - 10 * f, fmtLen(s.r));
                }
                if (fl.cang) {
                    back += P(s.c, rr, s.a0, s.a1);
                    const q1 = at(s.c, rr + 16 * f, m);
                    topText += T(q1.x, q1.y, deg(Math.abs(sw)), "#22c55e");
                }
            }
            const q = v[i - 1];
            if (fl.ang && q && ((q.type === "line" && s.type === "line") || !s.snapped)) {
                // 直前の進行方向(接線)から何度曲がるかを表示 + 延長線状の点線
                const t1 = endTangent(q), t2 = startTangent(s);
                const a1 = Math.atan2(t1.y, t1.x);
                const d = Math.atan2(Math.sin(Math.atan2(t2.y, t2.x) - a1), Math.cos(Math.atan2(t2.y, t2.x) - a1));
                const turn = Math.abs(d), r = 18 * f, ext = 42 * f;
                if (turn > 0.005) {
                    back += L(s.a, { x: s.a.x + t1.x * ext, y: s.a.y + t1.y * ext }, c);
                    back += L(s.a, { x: s.a.x + t2.x * ext, y: s.a.y + t2.y * ext }, c);
                    back += P(s.a, r, a1, a1 + d);
                    const p1 = at(s.a, r + 16 * f, a1 + d / 2);
                    topText += T(p1.x, p1.y, deg(turn), "#22c55e");
                }
            }
        });
        return o;
    };

    for (const p of paths) {
        if (p.hidden || (!exp && active && p === editing)) continue;
        p.segs.forEach(s => h += poly(s, p.color));
        const sd = p.showDim !== false;
        h += annot(p.segs, p.color, { len: cfg.len && sd, ang: cfg.ang && sd, rad: cfg.rad && sd, cang: cfg.cang && sd });
        p.segs.forEach(s => h += dot(s.a, p.color));
        if (p.segs.length) h += dot(p.segs[p.segs.length - 1].b, p.color);
    }

    if (active && !exp) {
        const c = editing ? editing.color : palette[paths.length % 15];
        const v = draft.segs.slice(), pv = preview();
        if (pv) v.push(pv);
        v.forEach(s => h += poly(s, c));
        h += annot(v, c, ALL);
        v.forEach(s => h += dot(s.a, c));
        if (v.length) h += dot(v[v.length - 1].b, c);
        else if (draft.tail) h += dot(draft.tail, c);

        // 再編集:スナップ先の両端を強調
        if (draft.segs.length && !draft.tail) {
            [draft.segs[0].a, draft.segs[draft.segs.length - 1].b].forEach(q =>
                h += `<circle cx="${q.x}" cy="${q.y}" r="${10 * f}" fill="none" stroke="${c}" stroke-width="${lw * f}"/>`);
        }

        if (snapHit && mode === "draw") h += `<circle cx="${snapHit.x}" cy="${snapHit.y}" r="${9 * f}" fill="none" stroke="#4cc2ff" stroke-width="${lw * f}"/>`;

        // 円弧の中心と円のガイド
        if (mode === "draw" && tool === "arc" && draft.tail && (arcC || cursor)) {
            const snapArc = shiftDown && draft.segs.length > 0;
            const freeCursor = snapArcPoint(cursor, draft.tail, arcC);
            const tc = snapArc ? tangentCircle(cursor) : null;
            const cc = arcC ? arcC.c : snapArc ? tc.c : freeCursor;
            const r = arcC ? arcC.r : snapArc ? tc.r : D(draft.tail, freeCursor);
            h += `<circle cx="${cc.x}" cy="${cc.y}" r="${r}" fill="none" stroke="${c}" stroke-width="${aw * f}" stroke-dasharray="${6 * f} ${6 * f}" opacity="0.6"/>`;
            h += dot(cc, "#ffffff", 3.5);
        }
    }

    // 縮尺バー(画像の左上)
    if (pxPerCm && nw) {
        const m = 0.02 * Math.min(nw, nh), bl = 10 * pxPerCm;
        const d = `M${m} ${m - 6 * f}V${m + 6 * f}M${m} ${m}H${m + bl}M${m + bl} ${m - 6 * f}V${m + 6 * f}`;
        h += `<path d="${d}" stroke="#000" stroke-width="${aw * 2.3 * f}" fill="none"/><path d="${d}" stroke="#fff" stroke-width="${aw * f}" fill="none"/>`;
        topText += T(m + bl / 2, m + 16 * f, fmtLen(bl));
    }

    // 縮尺設定中
    if (!exp && scaleMode && scalePts.length) {
        const sp = scalePts.slice();
        if (sp.length === 1 && cursor) sp.push(cursor);
        if (sp.length === 2) h += `<polyline points="${sp.map(q => q.x + "," + q.y).join(" ")}" stroke="#ffe04a" stroke-width="${lw * f}" fill="none"/>`;
        sp.forEach(q => h += dot(q, "#ffe04a"));
    }

    return back + h + topText;
}

function render() {
    layout();
    drawingLayer.innerHTML = `<g transform="translate(${ox} ${oy}) scale(${fit})">${build(1 / (scale * fit))}</g>`;
}

// ---------- 履歴 ----------
const cur = () => JSON.stringify(draft);
const snap = () => { undoS.push(cur()); redoS = []; };
function restore(s) { draft = JSON.parse(s); arcC = null; render(); }
// path単位の履歴(作図中以外): 確定・削除・名前・色・表示・縮尺
const gState = () => JSON.stringify({ paths, pxPerCm });
const gSnap = () => { gU.push(gState()); if (gU.length > 100) gU.shift(); gR = []; };
function gRestore(s) { const d = JSON.parse(s); paths = d.paths; pxPerCm = d.pxPerCm; dirty = true; ui(); list(); render(); }
function undo() {
    if (!active) { if (gU.length) { gR.push(gState()); gRestore(gU.pop()); } return; }
    if (undoS.length) { redoS.push(cur()); restore(undoS.pop()); }
}
function redo() {
    if (!active) { if (gR.length) { gU.push(gState()); gRestore(gR.pop()); } return; }
    if (redoS.length) { undoS.push(cur()); restore(redoS.pop()); }
}

// ---------- 作図 ----------
function startTail(p) {
    if (!draft.segs.length) { snap(); draft.tail = p; return; }
    const s = draft.segs, e = s[s.length - 1].b, tol = 14 / (scale * fit);
    if (D(p, e) < tol) { snap(); draft.tail = e; }
    else if (D(p, s[0].a) < tol) {
        snap();
        draft.segs = s.slice().reverse().map(rev);
        draft.tail = draft.segs[draft.segs.length - 1].b;
    } else msg(t("drawFromEdge"));
}

// 他のpathや作図中の線の端点に吸着(Shift/Ctrl中は無効)
function snapPoint(p) {
    snapHit = null;
    if (shiftDown || ctrlDown) return p;
    let best = 12 / (scale * fit), hp = null;
    const test = q => { const d = D(p, q); if (d < best && !(draft.tail && D(q, draft.tail) < 1e-6)) { best = d; hp = q; } };
    paths.forEach(pt => { if (!pt.hidden && pt !== editing) pt.segs.forEach(s => { test(s.a); test(s.b); }); });
    draft.segs.forEach(s => { test(s.a); test(s.b); });
    if (hp) { snapHit = hp; return { x: hp.x, y: hp.y }; }
    return p;
}

function draw(p) {
    if (tool === "segment") {
        if (!draft.tail) return startTail(p);
        const { p: ep, snapped } = snapLineEnd(p);
        const prev = draft.segs[draft.segs.length - 1];
        snap();
        // 直前のsegmentと平行(同一方向)に引かれた場合は1本の線に統合
        if (prev && prev.type === "line" && D(draft.tail, ep) > 1e-6) {
            const t1 = endTangent(prev);
            const d2 = D(draft.tail, ep);
            const t2 = { x: (ep.x - draft.tail.x) / d2, y: (ep.y - draft.tail.y) / d2 };
            const cross = Math.abs(t1.x * t2.y - t1.y * t2.x);
            const dot = t1.x * t2.x + t1.y * t2.y;
            if (cross < 1e-3 && dot > 0.999) {
                prev.b = ep;
                draft.tail = ep;
                return;
            }
        }
        draft.segs.push({ type: "line", a: draft.tail, b: ep, snapped });
        draft.tail = ep;
        return;
    }
    const free = !draft.segs.length || !shiftDown;   // Shift押下時のみ接線スナップ
    if (!draft.tail) return startTail(p);
    if (!arcC) {
        if (!free) {
            const tc = tangentCircle(p);
            arcC = { c: tc.c, r: tc.r, free: false };
            arcCW = tangentInc(tc.c, draft.tail, endTangent(draft.segs[draft.segs.length - 1]));
            arcDirBtn.textContent = arcCW ? "CW" : "CCW";
            radiusInput.value = +(pxPerCm ? tc.r / pxPerCm * UN[cfg.unit].k : tc.r).toFixed(3);
            return;
        }
        const cp = snapArcPoint(p, draft.tail, arcC);
        const r = D(draft.tail, cp);
        if (r < 1) return;
        arcC = { c: cp, r, free: true };
        radiusInput.value = +(pxPerCm ? r / pxPerCm * UN[cfg.unit].k : r).toFixed(3);
        return;
    }
    const endPt = snapArcPoint(p, arcC.c, arcC);
    const s = arcSeg(arcC.c, arcC.r, draft.tail, arcC.free ? null : endTangent(draft.segs[draft.segs.length - 1]), endPt, arcCW, !arcC.free);
    snap();
    draft.segs.push(s);
    draft.tail = s.b;
    arcC = null;
}

function erase(p) {
    const i = hit(p), n = draft.segs.length;
    if (i < 0) return;
    if (i > 0 && i < n - 1) return msg(t("eraseFromEdge"));
    if (!dragSnap) { snap(); dragSnap = true; }
    const s = draft.segs.splice(i, 1)[0];
    if (i === n - 1) draft.tail = s.a;
    arcC = null;
}

// ---------- UI ----------
function ui() {
    const d = active && mode === "draw";
    [drawBtn, eraseBtn, cancelBtn, confirmBtn].forEach(b => b.classList.toggle("hidden", !active));
    [segmentButton, arcButton].forEach(b => b.classList.toggle("hidden", !d));
    [radiusInput, rUnit, arcDirBtn].forEach(b => b.classList.toggle("hidden", !(d && tool === "arc")));
    arcDirBtn.textContent = arcCW ? "CW" : "CCW";
    ["sepA", "sepD"].forEach(i => $(i).classList.toggle("hidden", !active));
    $("sepB").classList.toggle("hidden", !d);
    drawBtn.classList.toggle("on", mode === "draw");
    eraseBtn.classList.toggle("on", mode === "erase");
    segmentButton.classList.toggle("on", tool === "segment");
    arcButton.classList.toggle("on", tool === "arc");
    scaleBtn.classList.toggle("on", scaleMode);
    canvas.classList.toggle("draw", active || scaleMode);
    rUnit.textContent = pxPerCm ? cfg.unit : "px";
}

function enterDraw(p) {
    active = true; editing = p; arcC = null; undoS = []; redoS = [];
    if (p && p.hidden) { p.hidden = false; list(); }
    draft = { segs: p ? structuredClone(p.segs) : [], tail: null };
    initSegs = JSON.stringify(draft.segs);
    mode = "draw"; tool = "segment";
    ui(); render();
    msg(p ? t("snapToContinue") : t("clickStart"));
}

function confirmPath() {
    if (!draft.segs.length) return msg(t("drawAtLeastOne"));
    const done = () => {
        active = false; editing = null; draft = { segs: [], tail: null }; arcC = null; dirty = true;
        ui(); list(); render();
    };
    if (editing) { gSnap(); editing.segs = draft.segs; done(); }
    else askName(t("pathName"), t("pathDefault", { n: paths.length + 1 }), n => { gSnap(); paths.push({ name: n, color: palette[paths.length % 15], segs: draft.segs }); done(); }, 10);
}

// ---------- サイドバー ----------
function list() {
    pathList.innerHTML = "";
    paths.forEach(p => {
        const d = document.createElement("div"), i = document.createElement("i"), s = document.createElement("span");
        d.className = "pathItem"; i.style.background = p.color; s.textContent = p.name;
        const eye = document.createElement("button"), off = p.hidden === true;
        eye.className = "eye"; eye.title = t("eyeTitle");
        eye.innerHTML = `<svg viewBox="0 0 24 24" width="18" height="18" fill="none" stroke="currentColor" stroke-width="2"><path d="M2 12s4-7 10-7 10 7 10 7-4 7-10 7S2 12 2 12z"/><circle cx="12" cy="12" r="3"/>${off ? '<path d="M3 3l18 18"/>' : ""}</svg>`;
        eye.onclick = () => { gSnap(); p.hidden = !off; dirty = true; list(); render(); };
        const dlb = document.createElement("button");
        dlb.className = "eye"; dlb.title = t("exportPy");
        dlb.innerHTML = `<svg viewBox="0 0 24 24" width="18" height="18" fill="none" stroke="currentColor" stroke-width="2"><path d="M12 4v11M7 11l5 5 5-5M5 20h14"/></svg>`;
        dlb.onclick = () => exportPy(p);
        d.append(i, s, dlb, eye);
        d.addEventListener("contextmenu", e => { e.preventDefault(); showMenu(p, e.clientX, e.clientY); });
        pathList.appendChild(d);
    });
}

const hideMenu = () => { menu.style.display = "none"; };

function showMenu(p, x, y) {
    menu.innerHTML = "";
    const add = (t, fn) => {
        const b = document.createElement("button");
        b.textContent = t;
        b.onclick = ev => { ev.stopPropagation(); fn(); };
        menu.appendChild(b);
    };
    add(t("recolor"), () => {
        menu.innerHTML = "";
        const g = document.createElement("div");
        g.className = "sw";
        palette.forEach(c => {
            const b = document.createElement("b");
            b.style.background = c;
            b.onclick = ev => { ev.stopPropagation(); gSnap(); p.color = c; dirty = true; hideMenu(); list(); render(); };
            g.appendChild(b);
        });
        menu.appendChild(g);
    });
    add(t("rename"), () => {
        hideMenu();
        askName(t("rename"), p.name, n => { gSnap(); p.name = n; dirty = true; list(); }, 10);
    });
    add(p.showDim === false ? t("showDim") : t("hideDim"), () => { hideMenu(); gSnap(); p.showDim = p.showDim === false; dirty = true; list(); render(); });
    add(t("edit"), () => {
        hideMenu();
        if (active) return msg(t("confirmFirst"));
        enterDraw(p);
    });
    add(t("exportPy"), () => { hideMenu(); exportPy(p); });
    add(t("delete"), () => {
        hideMenu();
        if (active && p === editing) return msg(t("confirmBeforeDelete"));
        askYes(t("deleteConfirm", { name: p.name }), () => { gSnap(); paths = paths.filter(q => q !== p); dirty = true; list(); render(); });
    });
    menu.style.display = "block";
    menu.style.left = Math.max(0, Math.min(x, innerWidth - menu.offsetWidth - 4)) + "px";
    menu.style.top = Math.max(0, Math.min(y, innerHeight - menu.offsetHeight - 4)) + "px";
}
document.addEventListener("click", hideMenu);

// ---------- ボタン ----------
newBtn.addEventListener("click", () => active ? msg(t("confirmFirst")) : enterDraw(null));
drawBtn.addEventListener("click", () => { mode = "draw"; arcC = null; ui(); });
eraseBtn.addEventListener("click", () => { mode = "erase"; arcC = null; ui(); render(); });
segmentButton.addEventListener("click", () => { tool = "segment"; arcC = null; ui(); render(); });
arcButton.addEventListener("click", () => { tool = "arc"; arcC = null; ui(); render(); });
undoBtn.addEventListener("click", undo);
doBtn.addEventListener("click", redo);
confirmBtn.addEventListener("click", confirmPath);
radiusInput.addEventListener("input", () => {
    // 入力した半径に合わせて中心を動かす（始点はランの端点のまま、接線方向も保つ）
    if (arcC && draft.tail) {
        const r = rpx();
        if (r > 1e-6) {
            const dx = arcC.c.x - draft.tail.x, dy = arcC.c.y - draft.tail.y;
            const d = Math.hypot(dx, dy) || 1;
            arcC.c = { x: draft.tail.x + dx / d * r, y: draft.tail.y + dy / d * r };
            arcC.r = r;
        }
    }
    render();
});
arcDirBtn.addEventListener("click", () => {
    arcCW = !arcCW;
    ui();
    render();
});

scaleBtn.addEventListener("click", () => {
    if (!currentImage) return msg(t("importFirst"));
    scaleMode = true; scalePts = []; ui();
    msg(t("specify10cm"), 0);
});

// importボタンをクリックしたとき
const guard = fn => (paths.length || dirty) ? askYes(t("discardConfirm"), fn) : fn();
importButton.addEventListener("click", () => guard(() => imageInput.click()));

// 画像が選択されたとき
imageInput.addEventListener("change", function (event) {
    const file = event.target.files[0];
    if (!file) return;
    const old = fieldImage.dataset.objUrl; if (old) URL.revokeObjectURL(old);
    fieldImage.dataset.objUrl = URL.createObjectURL(file); fieldImage.src = fieldImage.dataset.objUrl;
    paths = []; gU = []; gR = []; dirty = false; draft = { segs: [], tail: null }; active = false; editing = null; arcC = null; list();
    currentImage = fieldImage; imgName = file.name; imgBlob = file;
    scale = 1; posX = 0; posY = 0;
    pxPerCm = 0; scaleMode = false; scalePts = []; radiusInput.value = 100;   // 縮尺リセット
    event.target.value = "";
    ui(); updateImage();
});

// ---------- キャンバス操作 ----------
canvas.addEventListener("click", function (e) {
    if (e.button !== 0 || !currentImage) return;
    if (panMoved || spaceDown) { panMoved = false; return; }
    const raw = local(e), p = (active && mode === "draw" && !scaleMode) ? snapPoint(raw) : raw;
    if (scaleMode) {
        scalePts.push(p);
        if (scalePts.length === 2) {
            const d = D(scalePts[0], scalePts[1]);
            if (d > 0) { gSnap(); pxPerCm = d / 10; dirty = true; radiusInput.value = +(10 * UN[cfg.unit].k).toFixed(3); msg(t("scaleSet")); }
            scaleMode = false; scalePts = []; ui();
        }
        return render();
    }
    if (!active) return;
    if (mode === "erase") return;
    draw(p);
    render();
});

canvas.addEventListener("mousedown", function (e) {
    if (e.button !== 0 || spaceDown || !active || mode !== "erase" || !currentImage) return;
    e.preventDefault();
    erasing = true; dragSnap = false;
    cursor = local(e);
    erase(cursor);
    render();
});

canvas.addEventListener("mousemove", function (e) {
    shiftDown = e.shiftKey;
    ctrlDown = e.ctrlKey;
    cursor = local(e);
    if (active && mode === "draw") cursor = snapPoint(cursor); else snapHit = null;
    if (erasing && active && mode === "erase") erase(cursor);
    if (active || scaleMode) render();
});

window.addEventListener("mouseup", function () { erasing = false; dragSnap = false; });

// マウスホイール単体でズーム
function zoomAt(cx, cy, factor) {
    const r = canvas.getBoundingClientRect(), mx = cx - r.left - r.width / 2, my = cy - r.top - r.height / 2, old = scale;
    scale = Math.max(0.2, Math.min(scale * factor, 32));
    posX = mx - (mx - posX) * scale / old; posY = my - (my - posY) * scale / old;
    updateImage();
}
canvas.addEventListener("wheel", function (e) {
    if (!currentImage) return;
    e.preventDefault();
    zoomAt(e.clientX, e.clientY, e.ctrlKey ? Math.exp(-e.deltaY * 0.01) : e.deltaY < 0 ? 1.2 : 1 / 1.2);   // ctrl付き=ピンチ
}, { passive: false });

// 画像の移動: 中/右ボタン・Space+左ドラッグ・タッチ2本指・矢印キー
let isDragging = false, lastX = 0, lastY = 0;
canvas.addEventListener("contextmenu", e => e.preventDefault());
canvas.addEventListener("mousedown", function (e) {
    if (e.button === 0 && !spaceDown) panMoved = false;
    if (!(e.button === 1 || e.button === 2 || (e.button === 0 && spaceDown))) return;
    e.preventDefault();
    if (!currentImage) return;
    isDragging = true; panMoved = false; lastX = e.clientX; lastY = e.clientY;
});
window.addEventListener("mousemove", function (e) {
    if (!isDragging) return;
    posX += e.clientX - lastX; posY += e.clientY - lastY; panMoved = true;
    lastX = e.clientX; lastY = e.clientY;
    updateImage();
});
window.addEventListener("mouseup", () => { isDragging = false; });

// タッチ: 2本指でパン + ピンチ拡大(1本指のタップは作図)
const tps = new Map();
canvas.addEventListener("pointerdown", e => { if (e.pointerType !== "mouse") tps.set(e.pointerId, { x: e.clientX, y: e.clientY }); });
canvas.addEventListener("pointermove", e => {
    if (!tps.has(e.pointerId) || !currentImage) return;
    const before = [...tps.values()];
    tps.set(e.pointerId, { x: e.clientX, y: e.clientY });
    if (tps.size !== 2) return;
    const [a, b] = [...tps.values()], [pa, pb] = before;
    const d0 = Math.hypot(pa.x - pb.x, pa.y - pb.y), d1 = Math.hypot(a.x - b.x, a.y - b.y);
    posX += (a.x + b.x - pa.x - pb.x) / 2; posY += (a.y + b.y - pa.y - pb.y) / 2;
    if (d0 > 0) zoomAt((a.x + b.x) / 2, (a.y + b.y) / 2, d1 / d0); else updateImage();
});
["pointerup", "pointercancel", "pointerleave"].forEach(n => canvas.addEventListener(n, e => tps.delete(e.pointerId)));

// キーボード: Shift = 前の線に対して平行/垂直・接線スナップ / Ctrl = 絶対的な水平/垂直・円弧の絶対角度スナップ / Ctrl+Z = undo / Ctrl+Y = do / Esc = キャンセル
window.addEventListener("keydown", function (e) {
    if (e.key === "Shift") {
        shiftDown = true;
        if (active && mode === "draw") render();
    }
    if (e.key === "Control") {
        ctrlDown = true;
        if (active && mode === "draw") render();
    }
    if (!$("robotBox").classList.contains("hidden")) { if (e.key === "Escape") $("robotBox").classList.add("hidden"); return; }
    if (!$("nameBox").classList.contains("hidden")) { if (e.key === "Escape") $("nameCancel").click(); return; }
    if (/^(INPUT|SELECT|TEXTAREA)$/.test(e.target.tagName)) return;
    if (e.key === " ") { spaceDown = true; canvas.style.cursor = "grab"; e.preventDefault(); }
    const mv = { ArrowLeft: [40, 0], ArrowRight: [-40, 0], ArrowUp: [0, 40], ArrowDown: [0, -40] }[e.key];
    if (mv && currentImage) { posX += mv[0]; posY += mv[1]; updateImage(); e.preventDefault(); }
    if (currentImage && !e.ctrlKey && !e.metaKey) {
        const r = canvas.getBoundingClientRect(), cx = r.left + r.width / 2, cy = r.top + r.height / 2;
        if (e.key === "+" || e.key === "=") zoomAt(cx, cy, 1.2);
        else if (e.key === "-") zoomAt(cx, cy, 1 / 1.2);
        else if (e.key === "0") { scale = 1; posX = 0; posY = 0; updateImage(); }
    }
    if (active && !e.ctrlKey && !e.metaKey && !e.altKey) {
        const k0 = e.key.toLowerCase();
        if (k0 === "d") { mode = "draw"; arcC = null; ui(); }
        else if (k0 === "e") { mode = "erase"; arcC = null; ui(); render(); }
        else if (k0 === "s") { mode = "draw"; tool = "segment"; arcC = null; ui(); render(); }
        else if (k0 === "a") { mode = "draw"; tool = "arc"; arcC = null; ui(); render(); }
        else if (e.key === "Enter") confirmPath();
    }
    if (e.key === "Escape") {
        arcC = null; scaleMode = false; scalePts = [];
        msgBox.classList.remove("show"); ui(); render();
    }
    if (!(e.ctrlKey || e.metaKey)) return;
    const k = e.key.toLowerCase();
    if (k === "z" && !e.shiftKey) { e.preventDefault(); undo(); }
    else if (k === "y" || (k === "z" && e.shiftKey)) { e.preventDefault(); redo(); }
});

window.addEventListener("keyup", function (e) {
    if (e.key === " ") { spaceDown = false; canvas.style.cursor = ""; }
    if (e.key === "Shift") {
        shiftDown = false;
        if (active && mode === "draw") render();
    }
    if (e.key === "Control") {
        ctrlDown = false;
        if (active && mode === "draw") render();
    }
});

// ---------- 表示領域 ----------
function layout() {
    nw = fieldImage.naturalWidth; nh = fieldImage.naturalHeight;
    const W = workspace.offsetWidth, H = workspace.offsetHeight;
    fit = nw ? Math.min(W / nw, H / nh) : 1;
    ox = (W - nw * fit) / 2; oy = (H - nh * fit) / 2;
}

// 視点移動の限界: 画像がキャンバスの1/3だけ見える位置まで
function clampPan() {
    if (!nw) return;
    const W = canvas.clientWidth, H = canvas.clientHeight, iw = nw * fit * scale, ih = nh * fit * scale;
    const mx = W / 2 - Math.min(W / 3, iw) + iw / 2, my = H / 2 - Math.min(H / 3, ih) + ih / 2;
    posX = Math.max(-mx, Math.min(mx, posX));
    posY = Math.max(-my, Math.min(my, posY));
}
fieldImage.addEventListener("load", updateImage);
window.addEventListener("resize", updateImage);

// 連続する2本の線の角(a1: 基準方向, d: 内角の符号付き値)
function jd(q, s) {
    const t1 = endTangent(q), t2 = startTangent(s);
    const a1 = Math.atan2(-t1.y, -t1.x);
    const d = Math.atan2(t2.y, t2.x) - a1;
    return { a1, d: Math.atan2(Math.sin(d), Math.cos(d)) };
}

// ---------- 保存 / 読み込み / 書き出し ----------
function dl(blob, name) {
    const a = document.createElement("a");
    a.href = URL.createObjectURL(blob); a.download = name; a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
}

// zip(無圧縮で書き出し / 圧縮ありも読み込み可)
const crcT = (() => { const t = []; for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xEDB88320 ^ (c >>> 1) : c >>> 1; t.push(c >>> 0); } return t; })();
function crc32(u) { let c = ~0; for (let i = 0; i < u.length; i++) c = crcT[(c ^ u[i]) & 255] ^ (c >>> 8); return ~c >>> 0; }

function zipStore(files) {
    const enc = new TextEncoder(), parts = [], cd = [];
    let off = 0;
    for (const f of files) {
        const nm = enc.encode(f.name), crc = crc32(f.data), n = f.data.length;
        const h = new DataView(new ArrayBuffer(30));
        h.setUint32(0, 0x04034b50, true); h.setUint16(4, 20, true); h.setUint16(6, 0x0800, true);
        h.setUint32(14, crc, true); h.setUint32(18, n, true); h.setUint32(22, n, true); h.setUint16(26, nm.length, true);
        parts.push(new Uint8Array(h.buffer), nm, f.data);
        const c = new DataView(new ArrayBuffer(46));
        c.setUint32(0, 0x02014b50, true); c.setUint16(4, 20, true); c.setUint16(6, 20, true); c.setUint16(8, 0x0800, true);
        c.setUint32(16, crc, true); c.setUint32(20, n, true); c.setUint32(24, n, true); c.setUint16(28, nm.length, true); c.setUint32(42, off, true);
        cd.push(new Uint8Array(c.buffer), nm);
        off += 30 + nm.length + n;
    }
    const e = new DataView(new ArrayBuffer(22));
    e.setUint32(0, 0x06054b50, true); e.setUint16(8, files.length, true); e.setUint16(10, files.length, true);
    e.setUint32(12, cd.reduce((a, b) => a + b.length, 0), true); e.setUint32(16, off, true);
    return new Blob([...parts, ...cd, new Uint8Array(e.buffer)], { type: "application/zip" });
}

async function unzip(buf) {
    const u = new Uint8Array(buf), dv = new DataView(buf), out = {};
    let e = u.length - 22;
    const minE = Math.max(0, u.length - 65557);
    while (e >= minE && dv.getUint32(e, true) !== 0x06054b50) e--;
    if (e < minE) throw new Error("EOCD not found");
    let p = dv.getUint32(e + 16, true);
    const count = dv.getUint16(e + 10, true);
    for (let i = 0; i < count; i++) {
        if (p + 46 > u.length || dv.getUint32(p, true) !== 0x02014b50) throw new Error("Bad central directory");
        const m = dv.getUint16(p + 10, true), cs = dv.getUint32(p + 20, true), nl = dv.getUint16(p + 28, true);
        const xl = dv.getUint16(p + 30, true), cl = dv.getUint16(p + 32, true), lo = dv.getUint32(p + 42, true);
        const rawName = new TextDecoder().decode(u.subarray(p + 46, p + 46 + nl));
        const name = rawName.replace(/\\/g, "/").split("/").pop();
        const ds = lo + 30 + dv.getUint16(lo + 26, true) + dv.getUint16(lo + 28, true);
        const raw = u.subarray(ds, ds + cs);
        let data;
        if (m === 0) {
            data = raw;
        } else if (m === 8 && typeof DecompressionStream !== "undefined") {
            data = new Uint8Array(await new Response(new Blob([raw]).stream().pipeThrough(new DecompressionStream("deflate-raw"))).arrayBuffer());
        } else {
            throw new Error("Unsupported compression method: " + m);
        }
        out[rawName] = data;
        if (name) out[name] = data;
        p += 46 + nl + xl + cl;
    }
    return out;
}

const MIME = { png: "image/png", jpg: "image/jpeg", jpeg: "image/jpeg", webp: "image/webp", gif: "image/gif" };

// 保存: 元画像 + project.json を .hkrn(zip)にまとめる
async function saveHk(name) {
    const img = new Uint8Array(await imgBlob.arrayBuffer());
    const json = new TextEncoder().encode(JSON.stringify({ app: "hakarun", version: 2, image: { name: imgName, width: nw, height: nh }, pxPerCm, paths, robot }, null, 1));
    dl(zipStore([{ name: "project.json", data: json }, { name: imgName, data: img }]), safe(name) + ".hkrn");
    dirty = false;
}

function applyProject(d) {
    const num = v => Number.isFinite(+v) ? +v : 0, pt = q => ({ x: num(q && q.x), y: num(q && q.y) });
    paths = (d.paths || []).map(p => ({
        name: String(p.name || "path").slice(0, 10), color: /^#[0-9a-f]{6}$/i.test(p.color) ? p.color : "#ffffff",
        hidden: p.hidden === true, showDim: p.showDim === false ? false : undefined,
        segs: (p.segs || []).map(s => s.type === "arc"
            ? { type: "arc", c: pt(s.c), r: num(s.r), a0: num(s.a0), a1: num(s.a1), inc: !!s.inc, snapped: !!s.snapped, a: pt(s.a), b: pt(s.b) }
            : { type: "line", a: pt(s.a), b: pt(s.b), snapped: !!s.snapped })
    }));
    pxPerCm = Number(d.pxPerCm) > 0 ? Number(d.pxPerCm) : 0; gU = []; gR = [];
    if (d.robot) { robot = cleanRobot(d.robot); saveRobot(); }
    radiusInput.value = pxPerCm ? +(10 * UN[cfg.unit].k).toFixed(3) : 100;
    draft = { segs: [], tail: null }; arcC = null; active = false; editing = null; dirty = false;
    ui(); list(); render();
}

const jsonInput = $("jsonInput");
$("save").addEventListener("click", () => currentImage ? askName(t("saveAs"), defName(), saveHk) : msg(t("importFirst")));
$("open").addEventListener("click", () => active ? msg(t("confirmFirst")) : guard(() => jsonInput.click()));
jsonInput.addEventListener("change", async function (e) {
    const file = e.target.files[0];
    e.target.value = "";
    if (!file) return;
    try {
        if (/\.json$/i.test(file.name)) {   // 旧形式(JSONのみ)
            if (!currentImage) return msg(t("importImageOrHkrn"));
            const d = JSON.parse(await file.text());
            if (d.app !== "hakarun" || !Array.isArray(d.paths)) throw 0;
            const go = () => { applyProject(d); msg(t("loaded")); };
            if (d.image.width !== nw || d.image.height !== nh) askYes(t("sizeMismatchConfirm"), go); else go();
            return;
        }
        const files = await unzip(await file.arrayBuffer());
        const projKey = Object.keys(files).find(k => k === "project.json" || k.endsWith("/project.json"));
        if (!projKey) throw new Error("project.json missing");
        const d = JSON.parse(new TextDecoder().decode(files[projKey]));
        if (!Array.isArray(d.paths)) throw new Error("paths missing");
        const rawImgName = (d.image && d.image.name) || "";
        const baseImgName = rawImgName.replace(/\\/g, "/").split("/").pop();
        const imgKey = [rawImgName, baseImgName, ...Object.keys(files)].find(k => k && k !== projKey && files[k] && /\.(png|jpe?g|webp|gif)$/i.test(k));
        if (!imgKey) throw new Error("image missing");
        imgName = baseImgName || imgKey.split("/").pop();
        imgBlob = new Blob([files[imgKey]], { type: MIME[imgName.split(".").pop().toLowerCase()] || "image/png" });
        const prevUrl = fieldImage.dataset.objUrl;
        if (prevUrl) URL.revokeObjectURL(prevUrl);
        const objUrl = URL.createObjectURL(imgBlob);
        fieldImage.dataset.objUrl = objUrl;
        await new Promise((ok, ng) => {
            const onLoad = () => { cleanup(); ok(); };
            const onError = () => { cleanup(); ng(); };
            const cleanup = () => {
                fieldImage.removeEventListener("load", onLoad);
                fieldImage.removeEventListener("error", onError);
            };
            fieldImage.addEventListener("load", onLoad, { once: true });
            fieldImage.addEventListener("error", onError, { once: true });
            fieldImage.src = objUrl;
        });
        currentImage = fieldImage; scale = 1; posX = 0; posY = 0; scaleMode = false; scalePts = [];
        applyProject(d);
        if (typeof syncTopbarHeight === "function") syncTopbarHeight();
        requestAnimationFrame(() => { layout(); updateImage(); });
        msg(t("loaded"));
    } catch (err) {
        console.error("open project failed:", err);
        msg(t("invalidFile"));
    }
});

function exportPng(name) {
    layout();
    const W = canvas.clientWidth, H = canvas.clientHeight;
    const c = document.createElement("canvas");
    c.width = W; c.height = H;
    const x = c.getContext("2d");

    // キャンバス背景色
    x.fillStyle = getComputedStyle(canvas).backgroundColor || (cfg.theme === "light" ? "#e2e7ee" : "#0a0e14");
    x.fillRect(0, 0, W, H);

    // transform-origin: center center と同じ変換を再現して画像を描画
    x.save();
    x.translate(W / 2 + posX, H / 2 + posY);
    x.scale(scale, scale);
    x.translate(-W / 2, -H / 2);
    x.drawImage(fieldImage, ox, oy, nw * fit, nh * fit);
    x.restore();

    // 同じ変換 + 表示/非表示状態でSVGレイヤーを描画
    const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}" viewBox="0 0 ${W} ${H}">` +
        `<g transform="translate(${W / 2 + posX} ${H / 2 + posY}) scale(${scale}) translate(${-W / 2 + ox} ${-H / 2 + oy}) scale(${fit})">` +
        `${build(1 / (scale * fit), true)}</g></svg>`;
    const im = new Image();
    im.onload = () => {
        x.drawImage(im, 0, 0);
        c.toBlob(b => dl(b, safe(name) + ".png"));
    };
    im.src = "data:image/svg+xml;charset=utf-8," + encodeURIComponent(svg);
}

$("export").addEventListener("click", () => currentImage ? askName(t("exportAs"), defName(), exportPng) : msg(t("importFirst")));

// 未保存のまま閉じようとしたら確認
window.addEventListener("beforeunload", e => { if (dirty) { e.preventDefault(); e.returnValue = ""; } });

// ---------- 名前入力 / 設定 ----------
const safe = n => n.replace(/[\\/:*?"<>|]/g, "_");
const defName = () => imgName.replace(/\.[^.]+$/, "") || "hakarun";

function askName(label, def, cb, max = 60) {
    const inp = $("nameInput"), box = $("nameBox"), lbl = $("nameLabel");
    const close = () => { box.classList.add("hidden"); inp.onkeydown = null; };
    lbl.textContent = label || "";
    lbl.style.display = label ? "block" : "none";
    inp.classList.remove("hidden"); inp.maxLength = max; inp.value = def;
    box.classList.remove("hidden"); inp.focus(); inp.select();
    $("nameOk").onclick = () => { const v = inp.value.trim(); if (v) { close(); cb(v); } };
    $("nameCancel").onclick = close;
    inp.onkeydown = e => { if (e.key === "Enter") $("nameOk").onclick(); if (e.key === "Escape") close(); };
}

function askYes(label, cb) {
    const inp = $("nameInput"), box = $("nameBox"), lbl = $("nameLabel");
    const close = () => { box.classList.add("hidden"); inp.classList.remove("hidden"); };
    lbl.textContent = label; lbl.style.display = "block"; inp.classList.add("hidden");
    box.classList.remove("hidden");
    $("nameOk").onclick = () => { close(); cb(); };
    $("nameCancel").onclick = close;
}

function applyCfg() {
    try { localStorage.setItem("hakarun.cfg", JSON.stringify(cfg)); } catch (_) { }
    document.body.classList.toggle("light", cfg.theme === "light");
    ui(); render();
}
document.querySelectorAll("#settings [data-k]").forEach(el => {
    const k = el.dataset.k, cb = el.type === "checkbox";
    if (cb) el.checked = cfg[k]; else el.value = cfg[k];
    el.addEventListener("input", () => {
        const v = cb ? el.checked : el.type === "range" ? +el.value : el.value;
        if (k === "unit" && pxPerCm) radiusInput.value = +(radiusInput.value / UN[cfg.unit].k * UN[v].k).toFixed(3);
        cfg[k] = v; applyCfg();
    });
});
$("gear").addEventListener("click", e => { e.stopPropagation(); $("settings").classList.toggle("hidden"); });
$("settings").addEventListener("click", e => e.stopPropagation());
document.addEventListener("click", () => $("settings").classList.add("hidden"));

$("nameBox").classList.add("hidden");
applyCfg();

window.addEventListener("hakarun:langchange", () => { ui(); list(); render(); });

// ---------- キャンセル / ツールバー高さ / トリセツ ----------
function exitDraw() {
    active = false; editing = null; draft = { segs: [], tail: null }; arcC = null; snapHit = null;
    ui(); list(); render();
}
function cancelDraw() {
    if (!active) return;
    if (JSON.stringify(draft.segs) === initSegs) exitDraw(); else askYes(t("discardConfirm"), exitDraw);
}
cancelBtn.addEventListener("click", cancelDraw);
$("help").addEventListener("click", () => window.open("manual.html", "_blank"));

function syncTopbarHeight() {
    const tb = document.querySelector(".topbar");
    document.documentElement.style.setProperty("--topbar-h", tb.offsetHeight + "px");
    updateImage();
}
new ResizeObserver(syncTopbarHeight).observe(document.querySelector(".topbar"));

// ---------- Pybricks (.py) 書き出し ----------
const IDENT = /^[A-Za-z_][A-Za-z0-9_]*$/, HUBS = ["PrimeHub", "InventorHub", "EssentialHub", "TechnicHub"];
const KINDS = ["Motor", "ColorSensor", "UltrasonicSensor", "ForceSensor"], PORTS = [..."ABCDEF"];
const ROBOT0 = {
    hubClass: "PrimeHub", hubVar: "hub",
    devs: [{ v: "l_color", k: "ColorSensor", p: "E" }, { v: "r_color", k: "ColorSensor", p: "F" }, { v: "l_wheel", k: "Motor", p: "A", d: "CCW" },
        { v: "r_wheel", k: "Motor", p: "B", d: "CW" }, { v: "l_arm", k: "Motor", p: "C", d: "CW" }, { v: "r_arm", k: "Motor", p: "D", d: "CW" }],
    baseVar: "base", left: "l_wheel", right: "r_wheel", wd: 62.4, at: 96, gyro: true, ss: 500, sa: 500, tr: 500, ta: 500, then: "turn"
};
function cleanRobot(r) {
    const o = JSON.parse(JSON.stringify(ROBOT0));
    if (!r || typeof r !== "object") return o;
    const id = (v, d) => IDENT.test(v) ? v : d, pos = (v, d) => Number(v) > 0 ? Number(v) : d;
    o.hubClass = HUBS.includes(r.hubClass) ? r.hubClass : o.hubClass; o.hubVar = id(r.hubVar, o.hubVar); o.baseVar = id(r.baseVar, o.baseVar);
    if (Array.isArray(r.devs)) o.devs = r.devs.slice(0, 30).map((d, i) => ({
        v: id(d && d.v, "dev" + i), k: KINDS.includes(d && d.k) ? d.k : "Motor", p: PORTS.includes(d && d.p) ? d.p : "A", d: d && d.d === "CCW" ? "CCW" : "CW"
    }));
    const ms = o.devs.filter(d => d.k === "Motor").map(d => d.v);
    o.left = ms.includes(r.left) ? r.left : ms[0]; o.right = ms.includes(r.right) ? r.right : (ms[1] || ms[0]);
    o.wd = pos(r.wd, o.wd); o.at = pos(r.at, o.at); o.gyro = r.gyro !== false;
    ["ss", "sa", "tr", "ta"].forEach(k => o[k] = pos(r[k], o[k]));
    o.then = ["turn", "all", "none"].includes(r.then) ? r.then : "turn";
    return o;
}
let robot = (() => { try { return cleanRobot(JSON.parse(localStorage.getItem("hakarun.robot"))); } catch (_) { return cleanRobot(null); } })();
function saveRobot() { try { localStorage.setItem("hakarun.robot", JSON.stringify(robot)); } catch (_) { } }

function genPy(p) {
    const R = robot, mm = px => px / pxPerCm * 10, f = v => String(+v.toFixed(1)), b = R.baseVar;
    const head = s => { const t0 = s.type === "line" ? endTangent(s) : (s.inc ? { x: -Math.sin(s.a0), y: Math.cos(s.a0) } : { x: Math.sin(s.a0), y: -Math.cos(s.a0) }); return Math.atan2(t0.y, t0.x) * 180 / Math.PI; };
    const thn = k => (R.then === "all" || (R.then === "turn" && k === "turn")) ? ", then=Stop.HOLD" : "";
    const L = [`from pybricks.hubs import ${R.hubClass}`, "from pybricks.pupdevices import Motor, ColorSensor, UltrasonicSensor, ForceSensor",
        "from pybricks.parameters import Button, Color, Direction, Port, Side, Stop", "from pybricks.robotics import DriveBase",
        "from pybricks.tools import wait, StopWatch", "", `${R.hubVar} = ${R.hubClass}()`, ""];
    let pm = null;
    R.devs.forEach(d => {
        const m = d.k === "Motor";
        if (pm !== null && pm !== m) L.push("");
        pm = m;
        L.push(`${d.v} = ${d.k}(Port.${d.p}${m && d.d === "CCW" ? ", Direction.COUNTERCLOCKWISE" : ""})`);
    });
    L.push(`${b} = DriveBase(${R.left}, ${R.right}, wheel_diameter=${R.wd}, axle_track=${R.at})`);
    if (R.gyro) L.push(`${b}.use_gyro(True)`);
    L.push(`${b}.settings(${R.ss}, ${R.sa}, ${R.tr}, ${R.ta})`, "", `# path: ${p.name}  (generated by Hakarun)`, "# start: put the robot at the path start, facing along the first segment");
    let prev = null;
    p.segs.forEach(s => {
        if (prev) {
            let d = head(s) - (prev.type === "line" ? head(prev) : (() => { const t1 = endTangent(prev); return Math.atan2(t1.y, t1.x) * 180 / Math.PI; })());
            d = ((d + 540) % 360) - 180;
            if (Math.abs(d) >= 0.1) L.push(`${b}.turn(${f(d)}${thn("turn")})  # corner ${f(Math.abs(d))} deg ${d > 0 ? "right" : "left"}`);
        }
        if (s.type === "line") {
            const len = mm(D(s.a, s.b));
            if (len >= 0.05) L.push(`${b}.straight(${f(len)}${thn("line")})  # line ${f(len)} mm`);
        } else {
            const r = mm(s.r), a = Math.abs(s.a1 - s.a0) * 180 / Math.PI;
            L.push(`${b}.arc(${s.inc ? "" : "-"}${f(r)}, ${f(a)}${thn("arc")})  # arc R${f(r)} mm ${f(a)} deg ${s.inc ? "right" : "left"}`);
        }
        prev = s;
    });
    return L.join("\n") + "\n";
}

function exportPy(p) {
    if (!pxPerCm) return msg(t("needScale"));
    askName(t("exportAs"), p.name, n => dl(new Blob([genPy(p)], { type: "text/x-python" }), safe(n) + ".py"));
}

// ---------- ロボット設定画面 ----------
function openRobot() {
    const box = $("robotBox"), card = box.firstElementChild, R = robot;
    const mk = (tag, o = {}, ...kids) => { const e = Object.assign(document.createElement(tag), o); e.append(...kids); return e; };
    const sel = (opts, val, fn) => { const e = mk("select"); opts.forEach(o => e.add(new Option(o, o))); e.value = val; e.onchange = () => { fn(e.value); saveRobot(); }; return e; };
    const txt = (val, fn) => { const e = mk("input", { type: "text", value: val }); e.onchange = () => { if (IDENT.test(e.value)) { fn(e.value); saveRobot(); } else e.value = val; }; return e; };
    const num = (val, fn) => mk("input", { type: "number", value: val, step: "any", oninput: e => { const v = parseFloat(e.target.value); if (v > 0) { fn(v); saveRobot(); } } });
    const lab = s => mk("span", { textContent: s });
    const motors = () => R.devs.filter(d => d.k === "Motor").map(d => d.v);
    card.innerHTML = "";
    card.append(mk("h3", { textContent: t("robotTitle") }), mk("h3", { textContent: "Hub" }),
        mk("div", { className: "row" }, sel(HUBS, R.hubClass, v => R.hubClass = v), txt(R.hubVar, v => R.hubVar = v)),
        mk("h3", { textContent: "Devices" }));
    R.devs.forEach((d, i) => {
        const row = mk("div", { className: "row" }, txt(d.v, v => { if (R.left === d.v) R.left = v; if (R.right === d.v) R.right = v; d.v = v; openRobot(); }));
        row.append(sel(KINDS, d.k, v => { d.k = v; if (!R.devs.some(x => x.v === R.left && x.k === "Motor")) R.left = motors()[0]; if (!R.devs.some(x => x.v === R.right && x.k === "Motor")) R.right = motors()[1] || motors()[0]; openRobot(); }), sel(PORTS, d.p, v => d.p = v));
        if (d.k === "Motor") row.append(sel(["CW", "CCW"], d.d || "CW", v => d.d = v));
        row.append(mk("button", { textContent: "✕", onclick: () => { R.devs.splice(i, 1); const m = motors(); if (!m.includes(R.left)) R.left = m[0]; if (!m.includes(R.right)) R.right = m[1] || m[0]; saveRobot(); openRobot(); } }));
        card.append(row);
    });
    card.append(mk("div", { className: "row" }, mk("button", { textContent: "+", onclick: () => { R.devs.push({ v: "dev" + R.devs.length, k: "Motor", p: "A", d: "CW" }); saveRobot(); openRobot(); } })),
        mk("h3", { textContent: "DriveBase" }),
        mk("div", { className: "row" }, txt(R.baseVar, v => R.baseVar = v), lab("left"), sel(motors(), R.left, v => R.left = v), lab("right"), sel(motors(), R.right, v => R.right = v)),
        mk("div", { className: "row" }, lab("wheel_diameter"), num(R.wd, v => R.wd = v), lab("axle_track"), num(R.at, v => R.at = v)),
        mk("div", { className: "row" }, mk("label", {}, mk("input", { type: "checkbox", checked: R.gyro, onchange: e => { R.gyro = e.target.checked; saveRobot(); } }), " use_gyro(True)")),
        mk("div", { className: "row" }, lab("settings"), num(R.ss, v => R.ss = v), num(R.sa, v => R.sa = v), num(R.tr, v => R.tr = v), num(R.ta, v => R.ta = v)),
        mk("div", { className: "row" }, lab("then=Stop.HOLD :"), sel(["turn", "all", "none"], R.then, v => R.then = v)),
        mk("div", { className: "row" }, mk("button", { textContent: "reset", onclick: () => { robot = cleanRobot(null); saveRobot(); openRobot(); } }),
            mk("button", { className: "on", textContent: t("ok"), onclick: () => box.classList.add("hidden") })));
    box.classList.remove("hidden");
}
$("robotBtn").addEventListener("click", () => { $("settings").classList.add("hidden"); openRobot(); });
