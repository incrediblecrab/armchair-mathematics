```python
from itertools import product
from collections import Counter
from time import monotonic

V = range(50)
ALL = (1 << 50) - 1
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length() - 1
        m ^= z

def P(i,j): return 5*(i%5) + j%5
def Q(k,l): return 25 + 5*(k%5) + l%5
H = [0]*50
def edge(i,j):
    H[i] |= 1<<j
    H[j] |= 1<<i
for i,j in product(range(5), repeat=2):
    edge(P(i,j),P(i,j+1))
    edge(Q(i,j),Q(i,j+2))
    for k in range(5): edge(P(i,j),Q(k,i*k+j))

def cycles(a,b,c):
    f = ([P(i+a,j-b*i+c) for i,j in product(range(5),repeat=2)] +
         [Q(k+b,l+a*k+a*b+c) for k,l in product(range(5),repeat=2)])
    left = set(V)
    O = []
    while left:
        v = min(left)
        C = []
        while v in left:
            left.remove(v)
            C.append(v)
            v = f[v]
        assert v == C[0] and len(C) == 5
        O.append(C)
    return O

def normalizer_action(O):
    def mat(C):
        return [[sum(((H[I[0]]>>w)&1)<<i for i,w in enumerate(J))
                 for J in C] for I in C]
    A = mat(O)
    rot = [[((x<<s)|(x>>(5-s)))&31 for s in range(5)] for x in range(32)]
    G = set()
    for t in (1,2,3,4):
        T = [[C[(t*d)%5] for d in range(5)] for C in O]
        B = mat(T)
        def search(opts,chosen):
            if not opts:
                f = [None]*50
                for i,(j,s) in chosen.items():
                    for d,v in enumerate(O[i]):
                        f[v] = T[j][(d+s)%5]
                assert len(set(f)) == 50 and all(
                    sum(1<<f[w] for w in bits(H[v])) == H[f[v]] for v in V)
                G.add(tuple(chosen[i][0] for i in range(10)))
                return
            i = min(opts,key=lambda k:len(opts[k]))
            for j,s in opts[i]:
                rest = {k:[(l,h) for l,h in L if l!=j and
                           rot[A[i][k]][(h-s)%5]==B[j][l]]
                        for k,L in opts.items() if k!=i}
                if all(rest.values()):
                    search(rest,chosen|{i:(j,s)})
        # Composing with a power of the target generator normalizes shift 0.
        search({i:[(j,s) for j in range(10) if A[i][i]==B[j][j]
                   for s in (range(1) if i==0 else range(5))]
                for i in range(10)}, {})
    return sorted(G)

def completion(S):
    A = H.copy()
    for s in bits(S):
        for v in bits(H[s]):
            A[v] |= H[s] & ~(1<<v)
    assert sum(n.bit_count() for n in A) == 350+42*S.bit_count()
    return A

def path8(A,B):
    # Middle edge u<v; outer edges a-b and c-d are outside N[{u,v}].
    for u in V:
        for v in bits(A[u] & (-2<<u)):
            F = ALL & ~(B[u]|B[v])
            if F.bit_count()<4: continue
            L,R = A[u]&~B[v], A[v]&~B[u]
            if not L or not R: continue
            for b in bits(F):
                X0 = L & A[b]
                if not X0: continue
                for a in bits(F&A[b]):
                    X = X0 & ~B[a]
                    forbid = B[a]|B[b]
                    G,R1 = F&~forbid, R&~forbid
                    if not X or not R1 or G.bit_count()<2: continue
                    for c in bits(G):
                        Y0,X1 = R1&A[c], X&~B[c]
                        if not Y0 or not X1: continue
                        for d in bits(G&A[c]):
                            Y = Y0&~B[d]
                            if not Y: continue
                            for x in bits(X1&~B[d]):
                                ybit = Y&~B[x]
                                if ybit:
                                    y = (ybit&-ybit).bit_length()-1
                                    W = (a,b,x,u,v,y,c,d)
                                    assert len(set(W))==8 and all(
                                        ((A[w]>>W[j])&1)==(j==i+1)
                                        for i,w in enumerate(W) for j in range(i+1,8))
                                    return W
    return None

def dom(B,k):
    def solve(U,avail,k):
        if not U: return ()
        if not avail or not k: return None
        if k==1:
            return next(((i,) for i in bits(avail) if not U&~B[i]),None)
        x = min(bits(U),key=lambda u:(B[u]&avail).bit_count())
        choices = sorted(bits(B[x]&avail),key=lambda v:-(U&B[v]).bit_count())
        for v in choices:
            avail ^= 1<<v
            ans = solve(U&~B[v],avail,k-1)
            if ans is not None: return (v,)+ans
        return None
    if max(n.bit_count() for n in B)*k < 50: return None
    D = solve(ALL,ALL,k)
    if D is not None:
        assert len(D)<=k and all(any(B[v]>>w&1 for v in D) for w in V)
    return D

for par in ((1,1,0),(0,0,1)):
    start = monotonic()
    O = cycles(*par)
    G = normalizer_action(O)
    print("class",par,"normalizer image on 10 cycles",len(G),flush=True)
    bykind = [Counter(),Counter()]
    threshold = {}
    seen = set()
    tested = 0
    survivors = []
    free_by_size = Counter()
    for size in range(11):
        for m in range(1024):
            if m.bit_count()!=size or m in seen: continue
            images = [sum(1<<g[i] for i in bits(m)) for g in G]
            orb = set(images)
            stab = [g for g,im in zip(G,images) if im==m]
            assert m in orb and not seen.intersection(orb)
            seen.update(orb)
            S0 = sum(1<<v for i in bits(m) for v in O[i])
            marks = [(-1,1)]
            todo = set(range(10))
            while todo:
                j = min(todo)
                J = {g[j] for g in stab}
                assert J <= todo
                todo -= J
                marks.append((j,5*len(J)))
            for j,mult in marks:
                S = S0 if j==-1 else S0^(1<<O[j][0])
                A = completion(S)
                B = [n|(1<<i) for i,n in enumerate(A)]
                W = path8(A,B)
                D = dom(B,5)
                wt = mult*len(orb)
                kind = int(j!=-1)
                bykind[kind][(W is not None,D is not None)] += wt
                tested += 1
                if W is None:
                    free_by_size[S.bit_count()] += wt
                    if D is None:
                        survivors.append((m,j,wt))
                    else:
                        for k in range(1,len(D)):
                            E = dom(B,k)
                            if E is not None:
                                D = E
                                break
                        key = (kind,len(D))
                        rec = (S.bit_count(),m,j,tuple(bits(S)),D)
                        if key not in threshold or rec<threshold[key][1]:
                            threshold[key] = (threshold.get(key,(0,))[0],rec)
                        threshold[key] = (threshold[key][0]+wt,threshold[key][1])
        print("base size",size,"base masks covered",len(seen),"representatives tested",tested,
              "elapsed",round(monotonic()-start,1),flush=True)
    assert len(seen)==1024 and [sum(C.values()) for C in bykind]==[1024,51200]
    print("class",par,"(has P8,has dominating <=5): base, flips",
          [dict(C) for C in bykind],flush=True)
    print("P8-free by |S|, base and flips combined",sorted(free_by_size.items()),flush=True)
    print("P8-free by (is flip,exact domination number): "
          "(count,(smallest |S|,mask,flipped orbit,S,dominating set))",threshold,flush=True)
    print("survivors (base mask, flipped orbit or -1, multiplicity)",survivors,flush=True)
```
