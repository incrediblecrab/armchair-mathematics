```python
import itertools as it
import math
from collections import Counter
import numpy as np
from scipy.optimize import linear_sum_assignment

# Replay both best reported cores at each order. Compute R even when
# the rank bound already rules out a hit, and optimize the number of
# (3,3) vertices among all diagonals that actually give minimality.
seeds = {
    13: [
        (15,23,54,105,198,354,585,1800,3968,7312,7584,6672,4109),
        (2322,281,620,1169,5824,5123,1676,278,6210,6432,2276,297,531)],
    14: [
        (15,30,46,78,163,323,533,1604,3872,4289,14608,14480,9632,15872),
        (27,29,39,2074,14496,338,523,284,8388,7488,12032,12293,5792,1760)],
    15: [
        (15,23,39,71,169,340,610,1424,3106,5696,14360,24768,27520,24064,28936),
        (20485,1035,17200,1097,204,1106,325,1286,2115,14976,12802,20880,26672,1188,10792)],
    16: [
        (15,27,43,78,184,297,624,1105,2216,4688,11652,22536,58112,46980,50240,63488),
        (39,86,1065,45,202,270,25232,833,2148,4170,1073,29824,59520,45824,55552,36368)]}

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def transpose(B):
    C = [0]*len(B)
    for i,r in enumerate(B):
        for j in bits(r):
            C[j] |= 1<<i
    return C

def witnesses(B):
    n = len(B)
    U,pc = tables[n]
    C = transpose(B)
    N = np.zeros(1<<n,dtype=np.int32)
    for i,r in enumerate(B):
        b = 1<<i
        N[b:b*2] = N[:b] | r
    slack = pc[N]-np.minimum(n,pc+3)
    assert np.all(slack[1:]>=0)
    tight = (slack==0)&(U!=0)&(pc<=n-3)
    T,Nt = U[tight],N[tight]
    def pack(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    inside = [pack((T&(1<<i))!=0) for i in range(n)]
    absent = [pack((Nt&(1<<j))==0) for j in range(n)]
    W = {}
    for i,r in enumerate(B):
        for j in bits(r):
            w = inside[i]
            for a in bits(C[j]^(1<<i)):
                w &= ~inside[a]
            W[i,j] = w
    return W,inside,absent

def direct(B,M):
    n = len(B)
    full = (1<<n)-1
    assert sorted(M)==list(range(n)) and all(B[i]>>M[i]&1 for i in range(n))
    A = [sum(1<<M.index(j) for j in bits(r) if j!=M[i]) for i,r in enumerate(B)]
    rev = transpose(A)
    degree = [(rev[i].bit_count(),A[i].bit_count()) for i in range(n)]
    Slist = [sum(1<<v for v in x) for t in range(3) for x in it.combinations(range(n),t)]
    def reach(G,i,S):
        q = seen = 1<<i
        while q:
            b = q & -q
            add = G[b.bit_length()-1] & ~(S|seen)
            seen |= add
            q = (q^b)|add
        return seen
    for S in Slist:
        i = next(bits(full^S))
        assert reach(A,i,S)==reach(rev,i,S)==(full^S)
    seps = []
    for i,r in enumerate(A):
        for j in bits(r):
            A[i] ^= 1<<j
            S = next(S for S in Slist if not S&((1<<i)|(1<<j))
                     and not reach(A,i,S)&(1<<j))
            seps.append((i,j,tuple(bits(S))))
            A[i] ^= 1<<j
    return degree,len(Slist),seps

def audit(B):
    n = len(B)
    full = (1<<n)-1
    C = transpose(B)
    W,inside,absent = witnesses(B)
    assert all(W.values())
    edges = list(W)
    adds = [(a,b) for a,r in enumerate(B) for b in bits(full^r)]
    live = []
    for a,b in adds:
        live.append([w & ~(inside[a] if b==j else inside[a]&absent[b])
                     for (i,j),w in W.items()])
    # On vertices not used by an added edge, the degree flags are
    # unchanged. Every added edge is itself forced and has cost zero.
    P = np.full((n,n),n+1,dtype=np.int32)
    for i,j in edges:
        P[i,j] = int(B[i].bit_count()==4 and C[j].bit_count()==4)
    tab = [Counter() for _ in range(3)]
    best = [None]*3
    tests = [0]*3
    def run(hs):
        t = len(hs)
        tests[t] += 1
        extra = tuple(adds[h] for h in hs)
        R = list(extra)
        if t:
            L,K = live[hs[0]],live[hs[-1]]
            R.extend(e for z,e in enumerate(edges) if not (L[z]&K[z]))
        if tests[t] in (1,13,137,1237,10007):
            aug = list(B)
            for i,j in extra:
                aug[i] |= 1<<j
            fresh,_,_ = witnesses(aug)
            assert set(R)=={e for e,w in fresh.items() if not w}
        ur = {i for i,j in R}
        uc = {j for i,j in R}
        if len(ur)!=len(R) or len(uc)!=len(R):
            tab[t]['R_not_matching'] += 1
            return
        I = [i for i in range(n) if i not in ur]
        J = [j for j in range(n) if j not in uc]
        S = P[np.ix_(I,J)]
        a,b = linear_sum_assignment(S)
        cost = sum(int(P[i,j]) for i,j in R[t:])+int(S[a,b].sum())
        if cost>n:
            tab[t]['R_not_extendible'] += 1
            return
        tab[t][cost] += 1
        if best[t] is None or cost<best[t][0]:
            M = [-1]*n
            for i,j in R:
                M[i] = j
            for x,y in zip(a,b):
                M[I[x]] = J[y]
            aug = list(B)
            for i,j in extra:
                aug[i] |= 1<<j
            deg,checks,seps = direct(aug,M)
            low = [i for i,p in enumerate(deg) if p==(3,3)]
            assert len(low)==cost
            best[t] = (cost,extra,M,low,checks,len(seps))
            if cost==0:
                print("HIT core, added edges, diagonal:",B,extra,M)
                print("degree(in,out), strong deletion counts:",deg,[math.comb(n,s) for s in range(3)])
                print("arc list with separators:",seps,flush=True)
                raise SystemExit
    run(())
    for h in range(len(adds)):
        run((h,))
    for h,g in it.combinations(range(len(adds)),2):
        i,j = adds[h]
        a,b = adds[g]
        if i!=a and j!=b:
            run((h,g))
    assert tests==[1,len(adds),math.comb(len(adds),2)
                   -sum(math.comb(n-r.bit_count(),2) for r in (*B,*C))]
    assert tests==[sum(c.values()) for c in tab]
    return tests,tab,best

tables = {}
for n,cores in seeds.items():
    tables[n] = (np.arange(1<<n,dtype=np.int32),
                 np.fromiter((i.bit_count() for i in range(1<<n)),dtype=np.int8))
    for k,B in enumerate(cores,1):
        tests,tab,best = audit(B)
        print("n,seed",n,k,"tested",tests,
              "outcomes by t (integer = minimum number of (3,3) vertices):",
              [dict(c) for c in tab],flush=True)
        print("best by t (cost, additions, diagonal, low vertices, strong checks, critical arcs):",
              best,flush=True)
```
