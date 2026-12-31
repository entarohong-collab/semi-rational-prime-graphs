#!/usr/bin/env python3
r"""Exact checks for the paper on the Gruenberg--Kegel graph (2 - 3 - 13) and
solvable semi-rational groups. Integer arithmetic only; Python 3 standard library.

1. The two examples of Theorem 1.4:
   - G_126 = (C_7 : C_6) x C_3 is solvable and uniformly semi-rational with m = 5, GK graph 2 - 3 - 7;
   - G_234 = C_39 : C_6 (action by 17) has GK graph 2 - 3 - 13 and is not semi-rational (|B(a)| = 6 < 12).
2. The group M_72 = (C_3 x C_3) : Q_8 in GL_2(F_13) (Remarks 5.4 and 7.1(1)): 14 elements of order 4
   whose 5-eigenspaces are the 14 lines, a unique involution, hypothesis (R39), fixed spaces of
   dimension at most 1 for elements of order 3, and failure of semi-rationality at order 12.
3. The other groups of Remark 7.1 (orders 144, 216, 648; 432; 1296, twice), and in addition an
   extension of order 108 with quotient C_4 that is not semi-rational.
4. The numerical inequalities used in Sections 4 and 5, for small values of the parameters.
"""
from __future__ import annotations

import json
import math
import sys
from itertools import product


def check_sr_fast(elems, mul, gid, gens):
    """Exact order, conjugacy-class (via generator BFS), and semi-rationality checker."""
    inv = {}
    ords = {}
    for x in elems:
        c = x
        o = 1
        while c != gid:
            c = mul(c, x)
            o += 1
        ords[x] = o
        p = gid
        e = o - 1
        b = x
        while e:
            if e & 1:
                p = mul(p, b)
            b = mul(b, b)
            e >>= 1
        inv[x] = p

    gen_pairs = [(g, inv[g]) for g in gens]
    cls = {}
    cid = 0
    for x in elems:
        if x in cls:
            continue
        stack = [x]
        cls[x] = cid
        while stack:
            u = stack.pop()
            for g, gi in gen_pairs:
                v = mul(mul(g, u), gi)
                if v not in cls:
                    cls[v] = cid
                    stack.append(v)
        cid += 1

    sr = True
    bad = None
    for x in elems:
        o = ords[x]
        hit = set()
        c = x
        for k in range(1, o + 1):
            if math.gcd(k, o) == 1:
                hit.add(cls[c])
            c = mul(c, x)
        if len(hit) > 2:
            sr = False
            bad = (o, len(hit))
            break
    return sr, bad, ords, inv, cls


def is_solvable_finite(elems, mul, inv, gid):
    """Exact derived-series solvability check."""
    cur = set(elems)
    while len(cur) > 1:
        cur_list = list(cur)
        comm_gens = set()
        for a in cur_list:
            ia = inv[a]
            for b in cur_list:
                c = mul(mul(mul(a, b), ia), inv[b])
                comm_gens.add(c)
        nxt = {gid}
        stack = [gid]
        while stack:
            u = stack.pop()
            for g in comm_gens:
                v = mul(u, g)
                if v not in nxt:
                    nxt.add(v)
                    stack.append(v)
        if len(nxt) == len(cur):
            return False
        cur = nxt
    return True


def verify_boundaries():
    """Verify G_126 = (C_7 :_3 C_6) x C_3 and G_234 = C_39 :_{17} C_6."""
    # G_126 = (C_7 :_3 C_6) x C_3
    e126 = [(a, b, c) for a in range(7) for b in range(6) for c in range(3)]
    g126_id = (0, 0, 0)

    def m126(x, y):
        a1, b1, c1 = x
        a2, b2, c2 = y
        return ((a1 + pow(3, b1, 7) * a2) % 7, (b1 + b2) % 6, (c1 + c2) % 3)

    gens126 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    sr126, bad126, o126, inv126, cls126 = check_sr_fast(e126, m126, g126_id, gens126)
    assert sr126 and bad126 is None
    assert is_solvable_finite(e126, m126, inv126, g126_id)
    # Check USR with m = 5
    for x in e126:
        o = o126[x]
        # compute x^5
        x5 = g126_id
        for _ in range(5):
            x5 = m126(x5, x)
        allowed = {cls126[x], cls126[x5]}
        c = x
        for k in range(1, o + 1):
            if math.gcd(k, o) == 1:
                assert cls126[c] in allowed
            c = m126(c, x)
    ord_set126 = set(o126.values())
    assert 6 in ord_set126 and 21 in ord_set126 and 14 not in ord_set126

    # G_234 = C_39 :_{17} C_6
    e234 = [(a, b) for a in range(39) for b in range(6)]
    g234_id = (0, 0)

    def m234(x, y):
        a1, b1 = x
        a2, b2 = y
        return ((a1 + pow(17, b1, 39) * a2) % 39, (b1 + b2) % 6)

    gens234 = [(1, 0), (0, 1)]
    sr234, bad234, o234, inv234, cls234 = check_sr_fast(e234, m234, g234_id, gens234)
    assert (not sr234) and bad234[0] == 39
    assert is_solvable_finite(e234, m234, inv234, g234_id)
    ord_set234 = set(o234.values())
    assert 6 in ord_set234 and 39 in ord_set234 and 26 not in ord_set234
    # Exact |B_{G_234}(a)| = 6 < 12 = phi(39)/2
    a_gen = (1, 0)
    b_size = sum(1 for k in range(1, 39) if math.gcd(k, 39) == 1 and cls234[(k, 0)] == cls234[a_gen])
    assert b_size == 6

    return {
        "G126": {"order": 126, "solvable": True, "usr_m5": True, "gk_2_3_7": True},
        "G234": {"order": 234, "solvable": True, "sr": False, "gk_2_3_13": True, "B_a_size": b_size},
    }


def verify_m72():
    """M_72 = (C_3 x C_3) : Q_8 acting on F_13^2 (Remarks 5.4 and 7.1(1))."""
    Q8 = [(p, q) for p in range(4) for q in range(2)]

    def q8m(x, y):
        p1, q1 = x
        p2, q2 = y
        if q1 == 0:
            return ((p1 + p2) % 4, q2)
        p = (p1 - p2) % 4
        return (p, 1) if q2 == 0 else ((p + 2) % 4, 0)

    def act(q, ab):
        a, b = ab
        return (a, b) if q[1] == 0 else (a, (-b) % 3)

    elems = [((a, b), q) for a in range(3) for b in range(3) for q in Q8]

    def mul(x, y):
        ab1, q1 = x
        ab2, q2 = y
        ab2p = act(q1, ab2)
        return (((ab1[0] + ab2p[0]) % 3, (ab1[1] + ab2p[1]) % 3), q8m(q1, q2))

    gid = ((0, 0), (0, 0))
    gens = [((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 1))]
    sr, bad, ords, _, _ = check_sr_fast(elems, mul, gid, gens)
    assert not sr and bad == (12, 4), f"Expected M_72 to fail SR at order 12, got {sr}, {bad}"
    s4_cnt = sum(1 for o in ords.values() if o == 4)
    assert s4_cnt == 14, f"Expected |S_4(M_72)| = 14, got {s4_cnt}"

    # Verify M_72 covers all 14 projective lines of F_13^2 by 5-eigenvectors
    def mat_of(g):
        (a, b), (p, q) = g
        s = pow(3, a, 13)
        d0 = (s * pow(3, b, 13)) % 13
        d1 = (s * pow(9, b, 13)) % 13
        ip0 = pow(5, p, 13)
        ip1 = pow(8, p, 13)
        if q == 0:
            return ((d0 * ip0 % 13, 0), (0, d1 * ip1 % 13))
        return ((0, (d0 * ip0 * 12) % 13), ((d1 * ip1) % 13, 0))

    covered_lines = set()
    for g in elems:
        if ords[g] == 4:
            M = mat_of(g)
            for x0 in range(13):
                for x1 in range(13):
                    if x0 == 0 and x1 == 0:
                        continue
                    y0 = (M[0][0] * x0 + M[0][1] * x1) % 13
                    y1 = (M[1][0] * x0 + M[1][1] * x1) % 13
                    if y0 == (5 * x0) % 13 and y1 == (5 * x1) % 13:
                        if x0 != 0:
                            inv0 = pow(x0, 11, 13)
                            covered_lines.add((1, (x1 * inv0) % 13))
                        else:
                            covered_lines.add((0, 1))
    assert len(covered_lines) == 14, f"Expected all 14 lines covered, got {len(covered_lines)}"

    # Remark 5.4: -I is the only involution, (R39) holds, and dim C_V(y) <= 1 for ord(y) = 3.
    mats = {g: mat_of(g) for g in elems}
    assert len(set(mats.values())) == 72
    for g in elems:
        for h in elems:
            A, B = mats[g], mats[h]
            AB = tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) % 13 for j in range(2)) for i in range(2))
            assert AB == mats[mul(g, h)]
    assert [mats[g] for g in elems if ords[g] == 2] == [((12, 0), (0, 12))]
    inverse = {g: next(h for h in elems if mul(g, h) == gid) for g in elems}

    def apply(g, v):
        M = mats[g]
        return ((M[0][0] * v[0] + M[0][1] * v[1]) % 13, (M[1][0] * v[0] + M[1][1] * v[1]) % 13)

    vectors = [v for v in product(range(13), repeat=2) if v != (0, 0)]
    fixed_dims = set()
    for y in (g for g in elems if ords[g] == 3):
        fixed = [v for v in vectors if apply(y, v) == v]
        assert len(fixed) in (0, 12)
        fixed_dims.add(1 if fixed else 0)
        y2 = mul(y, y)
        conj = {g: mul(mul(g, y), inverse[g]) for g in elems}
        normalizer = [g for g in elems if conj[g] in (y, y2)]
        centralizer = [g for g in elems if conj[g] == y]
        for v in fixed:
            five, three, two = (tuple(c * x % 13 for x in v) for c in (5, 3, 2))
            assert any(ords[t] == 4 and apply(t, v) == five for t in normalizer)
            assert any(ords[u] in (1, 3, 9) and apply(u, v) == three for u in centralizer)
            assert any(ords[g] % 12 == 0 and apply(g, v) == two for g in normalizer)
    assert fixed_dims == {0, 1}
    return {"order": len(elems), "sr": sr, "bad": list(bad), "s4": s4_cnt, "lines_covered": len(covered_lines),
            "unique_involution": True, "r39": True, "fixed_space_dims_order3": sorted(fixed_dims)}


def verify_extension_examples():
    """Verify H_108, H_144, H_216, H_432, H_648, and both F_3^3 : 2.S_4 extensions."""
    def es_m(u, v):
        return ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3, (u[2] + v[2] + u[0] * v[1]) % 3)

    # H_108 = ES_27 : C_4
    def act_c4(r, u):
        x, y, z = u
        for _ in range(r):
            x, y, z = y, (-x) % 3, (z - x * y) % 3
        return (x, y, z)

    e108 = [(u, r) for u in product(range(3), repeat=3) for r in range(4)]
    m108 = lambda a, b: (es_m(a[0], act_c4(a[1], b[0])), (a[1] + b[1]) % 4)
    sr108, bad108, o108, _, _ = check_sr_fast(
        e108, m108, ((0, 0, 0), 0), [((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 0), 1)]
    )
    assert (not sr108) and bad108 == (12, 4)

    # Q_8 and Q_16
    Q8 = [(p, q) for p in range(4) for q in range(2)]

    def q8m(x, y):
        p1, q1 = x
        p2, q2 = y
        if q1 == 0:
            return ((p1 + p2) % 4, q2)
        p = (p1 - p2) % 4
        return (p, 1) if q2 == 0 else ((p + 2) % 4, 0)

    Q16 = [(p, q) for p in range(8) for q in range(2)]

    def q16m(x, y):
        p1, q1 = x
        p2, q2 = y
        if q1 == 0:
            return ((p1 + p2) % 8, q2)
        p = (p1 - p2) % 8
        return (p, 1) if q2 == 0 else ((p + 4) % 8, 0)

    # H_144 = F_3^2 : Q_16 (genuine SR)
    def act_q16_2(g, u):
        p, q = g
        x, y = u
        if q:
            x, y = x, (-y) % 3
        for _ in range(p):
            x, y = y, (-x) % 3
        return (x, y)

    e144 = [(u, g) for u in product(range(3), repeat=2) for g in Q16]
    m144 = lambda x, y: (
        ((x[0][0] + act_q16_2(x[1], y[0])[0]) % 3, (x[0][1] + act_q16_2(x[1], y[0])[1]) % 3),
        q16m(x[1], y[1]),
    )
    sr144, bad144, o144, _, _ = check_sr_fast(
        e144, m144, ((0, 0), (0, 0)), [((1, 0), (0, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 1))]
    )
    assert sr144 and bad144 is None
    s4_144 = sum(1 for o in o144.values() if o == 4)
    assert s4_144 == 42
    assert sum(1 for o in o144.values() if o == 2) == 1

    # H_432 = ES_27 : Q_16 (fails SR at order 24)
    def act_q16_es(g, u):
        p, q = g
        x, y, z = u
        if q:
            x, y, z = x, (-y) % 3, (-z) % 3
        for _ in range(p):
            x, y, z = y, (-x) % 3, (z - x * y) % 3
        return (x, y, z)

    e432 = [(u, g) for u in product(range(3), repeat=3) for g in Q16]
    m432 = lambda x, y: (es_m(x[0], act_q16_es(x[1], y[0])), q16m(x[1], y[1]))
    sr432, bad432, _, _, _ = check_sr_fast(
        e432, m432, ((0, 0, 0), (0, 0)), [((1, 0, 0), (0, 0)), ((0, 1, 0), (0, 0)), ((0, 0, 0), (1, 0)), ((0, 0, 0), (0, 1))]
    )
    assert (not sr432) and bad432 == (24, 4)

    # H_216 = ES_27 : Q_8 (genuine SR, non-abelian O_3)
    def act_es_q8(q, u):
        return u if q[1] == 0 else ((-u[0]) % 3, (-u[1]) % 3, u[2])

    e216 = [(u, q) for u in product(range(3), repeat=3) for q in Q8]
    m216 = lambda x, y: (es_m(x[0], act_es_q8(x[1], y[0])), q8m(x[1], y[1]))
    sr216, bad216, o216, _, _ = check_sr_fast(
        e216, m216, ((0, 0, 0), (0, 0)), [((1, 0, 0), (0, 0)), ((0, 1, 0), (0, 0)), ((0, 0, 0), (1, 0)), ((0, 0, 0), (0, 1))]
    )
    assert sr216 and bad216 is None
    s4_216 = sum(1 for o in o216.values() if o == 4)
    assert s4_216 == 38
    assert sum(1 for o in o216.values() if o == 2) == 1

    # H_648 = F_3^3 : SL_2(3) (genuine SR)
    c_tbl = {
        (0, 0): (0, 0), (2, 0): (2, 0),
        (1, 0): (0, 1), (3, 0): (2, 1),
        (0, 1): (1, 1), (2, 1): (3, 1),
        (1, 1): (1, 0), (3, 1): (3, 0),
    }

    def mul_sl(x, y):
        q1, r1 = x
        q2, r2 = y
        for _ in range(r1):
            q2 = c_tbl[q2]
        return (q8m(q1, q2), (r1 + r2) % 3)

    def act_sl(g, v):
        q, r = g
        x0, x1, x2 = v
        for _ in range(r):
            x0, x1, x2 = x2, x0, x1
        if q in ((0, 0), (2, 0)):
            s0, s1, s2 = 1, 1, 1
        elif q in ((1, 0), (3, 0)):
            s0, s1, s2 = 1, 2, 2
        elif q in ((0, 1), (2, 1)):
            s0, s1, s2 = 2, 1, 2
        else:
            s0, s1, s2 = 2, 2, 1
        return ((s0 * x0) % 3, (s1 * x1) % 3, (s2 * x2) % 3)

    SL23 = [(q, r) for q in Q8 for r in range(3)]
    e648 = [(v, g) for v in product(range(3), repeat=3) for g in SL23]
    m648 = lambda x, y: (
        (
            (x[0][0] + act_sl(x[1], y[0])[0]) % 3,
            (x[0][1] + act_sl(x[1], y[0])[1]) % 3,
            (x[0][2] + act_sl(x[1], y[0])[2]) % 3,
        ),
        mul_sl(x[1], y[1]),
    )
    sr648, bad648, o648, _, _ = check_sr_fast(
        e648,
        m648,
        ((0, 0, 0), ((0, 0), 0)),
        [((1, 0, 0), ((0, 0), 0)), ((0, 0, 0), ((1, 0), 0)), ((0, 0, 0), ((0, 1), 0)), ((0, 0, 0), ((0, 0), 1))],
    )
    assert sr648 and bad648 is None
    s4_648 = sum(1 for o in o648.values() if o == 4)
    assert s4_648 == 54
    assert sum(1 for o in o648.values() if o == 2) == 1

    # Binary octahedral group 2.S_4 (SmallGroup(48, 28), unique involution, inside SL_2(F_7))
    # acting on F_3^3 via both 3-dim S_4 representations (std and std*sgn)
    def mm7(A, B):
        return (
            ((A[0][0] * B[0][0] + A[0][1] * B[1][0]) % 7, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % 7),
            ((A[1][0] * B[0][0] + A[1][1] * B[1][0]) % 7, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % 7),
        )

    def pow7(M, k):
        R = ((1, 0), (0, 1))
        for _ in range(k):
            R = mm7(R, M)
        return R

    I7 = ((1, 0), (0, 1))
    Z7 = ((6, 0), (0, 6))
    a7 = ((3, 6), (1, 0))
    i7 = pow7(a7, 2)
    a7inv = pow7(a7, 7)
    sl27 = [((x, y), (z, w)) for x in range(7) for y in range(7) for z in range(7) for w in range(7) if (x * w - y * z) % 7 == 1]
    j7 = next(M for M in sl27 if mm7(M, M) == Z7 and mm7(M, a7) == mm7(a7inv, M))
    c7 = next(M for M in sl27 if pow7(M, 3) == I7 and mm7(M, i7) == mm7(j7, M) and mm7(M, j7) == mm7(mm7(i7, j7), M))
    G2S4 = {I7}
    st = [I7]
    while st:
        u = st.pop()
        for g in (a7, j7, c7):
            v = mm7(u, g)
            if v not in G2S4:
                G2S4.add(v)
                st.append(v)
    assert len(G2S4) == 48
    assert sum(1 for g in G2S4 if g != I7 and mm7(g, g) == I7) == 1
    L24 = {I7}
    st = [I7]
    while st:
        u = st.pop()
        for g in (i7, j7, c7):
            v = mm7(u, g)
            if v not in L24:
                L24.add(v)
                st.append(v)
    assert len(L24) == 24

    def mm3(A, B):
        return tuple(tuple(sum(A[r][k] * B[k][c] for k in range(3)) % 3 for c in range(3)) for r in range(3))

    def neg3(A):
        return tuple(tuple((-x) % 3 for x in row) for row in A)

    J3 = ((2, 0, 0), (0, 1, 0), (0, 0, 2))
    C3 = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
    A3_std = ((2, 0, 0), (0, 0, 1), (0, 2, 0))
    rep_std = {I7: ((1, 0, 0), (0, 1, 0), (0, 0, 1))}
    st = [I7]
    while st:
        u = st.pop()
        for g, M in ((a7, A3_std), (j7, J3), (c7, C3)):
            v = mm7(u, g)
            R = mm3(rep_std[u], M)
            if v in rep_std:
                assert rep_std[v] == R
            else:
                rep_std[v] = R
                st.append(v)
    rep_sgn = {g: (rep_std[g] if g in L24 else neg3(rep_std[g])) for g in G2S4}

    res_2s4 = {}
    for name, rep, exp_ord in (("std", rep_std, 12), ("std_sgn", rep_sgn, 24)):
        e1296 = [(v, g) for v in product(range(3), repeat=3) for g in G2S4]

        def apply3(M, v):
            return tuple(sum(M[r][k] * v[k] for k in range(3)) % 3 for r in range(3))

        def m1296(x, y):
            v1, g1 = x
            v2, g2 = y
            gv2 = apply3(rep[g1], v2)
            return (((v1[0] + gv2[0]) % 3, (v1[1] + gv2[1]) % 3, (v1[2] + gv2[2]) % 3), mm7(g1, g2))

        sr, bad, _, _, _ = check_sr_fast(
            e1296, m1296, ((0, 0, 0), I7), [((1, 0, 0), I7), ((0, 0, 0), a7), ((0, 0, 0), j7), ((0, 0, 0), c7)]
        )
        assert (not sr) and bad == (exp_ord, 4), f"2.S_4 {name}: got {sr}, {bad}"
        res_2s4[name] = {"order": 1296, "sr": sr, "bad": list(bad)}

    return {
        "H108_ES27_C4": {"order": 108, "sr": sr108, "bad": list(bad108), "s4": sum(1 for o in o108.values() if o == 4)},
        "H144_F3sq_Q16": {"order": 144, "sr": sr144, "s4": s4_144},
        "H216_ES27_Q8": {"order": 216, "sr": sr216, "s4": s4_216},
        "H432_ES27_Q16": {"order": 432, "sr": sr432, "bad": list(bad432)},
        "H648_F3cu_SL23": {"order": 648, "sr": sr648, "s4": s4_648},
        "H1296_F3cu_2S4": res_2s4,
    }


def verify_arithmetic_bounds():
    def v3(n):
        c = 0
        while n > 0 and n % 3 == 0:
            c += 1
            n //= 3
        return c

    def v3_fact(n):
        return sum(v3(k) for k in range(1, n + 1))

    # Legendre bound and the bound for the order of a 3-subgroup of GL_d(F_13)
    for d in range(1, 201):
        assert 2 * v3_fact(d) <= d - 1
        assert d + v3_fact(d) <= 2 * d - 1
    # last step of the bound for inverted elements: p swapped pairs, f fixed summands, t = 2p + f >= 2
    for t in range(2, 201):
        for p in range(t // 2 + 1):
            assert p + (t - 2 * p) >= 1 + v3_fact(t)
    # counting operators of order 4 against the 13^r + 1 eigenspaces needed for a covering
    for r in range(2, 31):
        assert 2 * (9 ** r) < (13 ** r) + 1
        assert 6 + 12 * (3 ** r) < (13 ** r) + 1
    # 3^d > 13^e for d = 3 * 13^(e-1), the multiplicative order of 3 modulo 13^e
    for e in range(1, 5):
        d = 3 * 13 ** (e - 1)
        assert pow(3, d, 13 ** e) == 1 and all(pow(3, d // q, 13 ** e) != 1 for q in (3, 13) if d % q == 0)
        assert 13 ** e < 3 ** d
    return {
        "legendre_bound_checked_for_d": [1, 200],
        "inverted_elements_bound_checked_for_t": [2, 200],
        "operator_counts_checked_for_r": [2, 30],
        "order_of_3_mod_13_power_checked_for_e": [1, 4],
    }


def main():
    report = {
        "boundaries": verify_boundaries(),
        "m72": verify_m72(),
        "extension_examples": verify_extension_examples(),
        "arithmetic_bounds": verify_arithmetic_bounds(),
        "status": "ALL_EXACT_CHECKS_PASSED",
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
