```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from time import monotonic
import gzip, json
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

graphs = [
    ([1,1,1,6,6,6,6,6],[164,84,11,196,162,81,42,25]),
    ([1,1,2,5,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,1,3,4,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,2,2,5,5,6,6,6],[134,81,41,84,42,148,138,97]),
    ([1,2,3,4,5,6,6,6],[134,73,49,50,76,140,146,97])]
out = Path(mkdtemp(prefix="mc3-ap14-exterior-"))

def encode(w,A):
    T = [t for t,m in enumerate(w) for _ in range(m)]
    V = range(len(T))
    pre = [i-T.index(t) for i,t in enumerate(T)]
    post = [w[t]-1-pre[i] for i,t in enumerate(T)]
    C = [[1]]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*xs):
        if 1 in xs: return
        c = list(dict.fromkeys(x for x in xs if x!=-1))
        if not any(-x in c for x in c): C.append(c)
    def card(xs,k,equal=False):
        nonlocal nv
        if k==0:
            C.extend([-x] for x in xs)
            return
        func = CardEnc.equals if equal else CardEnc.atmost
        enc = func(xs,bound=k,top_id=nv,encoding=EncType.seqcounter)
        nv = max(nv,enc.nv)
        C.extend(enc.clauses)

    O = [[-1]*len(V) for _ in V]
    for i,j in combinations(V,2):
        o = 1 if T[i]==T[j] else var()
        O[i][j],O[j][i] = o,-o
    for i,j,k in combinations(V,3):
        add(-O[i][j],-O[j][k],O[i][k])
        add(O[i][j],O[j][k],-O[i][k])
    red = [(i,j) for i,j in combinations(V,2) if A[T[i]]>>T[j]&1]
    slack = len(red)-210
    ends = [[var() for i in V] for side in range(2)]
    missing = []
    indep = [m for m in range(1,256)
             if all(not A[t]&m for t in range(8) if m>>t&1)
             and all(A[t]&m for t in range(8) if not m>>t&1)]
    for side,Y in enumerate(ends):
        card(Y,7,True)
        for i in V:
            for j in V:
                if i!=j:
                    add(-Y[i],Y[j],O[j][i] if side else O[i][j])
        for i,j in red:
            if slack==0:
                add(-Y[i],-Y[j])
            else:
                m = var()
                add(-Y[i],-Y[j],m)
                missing.append(m)
        if slack==0:
            # At either end the seven types are contained in a single blue clique.
            zs = []
            for mask in indep:
                z = var()
                zs.append(z)
                for i in V:
                    if not mask>>T[i]&1: add(-z,-Y[i])
            add(*zs)
    for i in V: add(-ends[0][i],-ends[1][i])
    if missing: card(missing,slack)

    B = [[j for j in V if i!=j and not A[T[i]]>>T[j]&1] for i in V]
    F = {}
    for i in V:
        for j in B[i]:
            o = O[i][j]
            for r in range(1,14):
                d = 13-r
                if o==-1 or (pre[i]>=(d+1)//2 and post[j]>=d//2):
                    f = -1
                elif r==1 or (T[i]==T[j] and j-i>=r):
                    f = o
                else:
                    f = var()
                    add(-f,o)
                F[r,i,j] = f
                if r==1: add(-o,f)
                if r>=3: add(-f,F[r-2,i,j])
    for m in indep:
        I = [int(bool(m>>t&1)) for t in T]
        n = sum(I)
        P = {}
        def ge(i,h):
            if h<=I[i]*pre[i]: return 1
            if h>n-I[i]*(1+post[i]): return -1
            if (i,h) not in P: P[i,h] = var()
            return P[i,h]
        for i in V:
            for h in range(1,n+1): add(-ge(i,h),ge(i,h-1))
            for j in V:
                if i==j or O[i][j]==-1 or not (I[i] or I[j]): continue
                for h in range(n+1):
                    add(-O[i][j],-ge(i,h),ge(j,h+I[i]))
        for i in V:
            for j in B[i]:
                o = O[i][j]
                if o==-1 or not (I[i] or I[j]): continue
                for r in range(1,14):
                    f = F[r,i,j]
                    first,second = (i,j) if r%2 else (j,i)
                    if I[second] and r>=2:
                        gap = r-1+I[i]
                        for h in range(n-gap+1):
                            add(-o,ge(i,h+1),-ge(j,h+gap),f)
                    if I[first] and r<13:
                        d = 13-r
                        add(-f,-ge(i,(d+1)//2),ge(j,n-I[j]-d//2+1))
    for i in V:
        for j in B[i]:
            if O[i][j]==-1: continue
            for r in range(1,13):
                f = F[r,i,j]
                if f==-1: continue
                if pre[i]: add(-f,F[r,i-1,j])
                if post[j]: add(-f,F[r,i,j+1])
                if r%2:
                    for k in B[i]:
                        if k!=j: add(-f,-O[j][k],F[r+1,i,k])
                    for k in B[j]:
                        if k!=i: add(-f,-O[k][i],F[r,k,j])
                else:
                    for k in B[j]:
                        if k!=i: add(-f,-O[k][i],F[r+1,k,j])
                    for k in B[i]:
                        if k!=j: add(-f,-O[j][k],F[r,i,k])
    return C,nv,T,O

def counts(word,A):
    pairs = list(combinations(range(len(word)),2))
    blue = {e for e in pairs if not A[word[e[0]]]>>word[e[1]]&1}
    tri = sum(not any(e in blue for e in combinations(q,2))
              for q in combinations(range(len(word)),3))
    F = dict.fromkeys(blue,1)
    for r in range(2,14):
        if r%2: F = {(i,j):sum(F.get((i,b),0) for b in range(j+1,len(word))) for i,j in blue}
        else: F = {(i,j):sum(F.get((a,j),0) for a in range(i)) for i,j in blue}
    mask = hex(sum(int(e not in blue)<<h for h,e in enumerate(pairs)))
    return mask,tri,sum(F.values())

def verify(C,trace):
    # Rebuild periodically, honoring learned-clause deletions for speed.
    # Retaining every original clause and ignoring unmatched deletions is sound.
    tick = monotonic()
    n = 0
    active = {}
    V = Minisat22(bootstrap_with=C)
    try:
        for line in trace:
            delete = line.startswith("d")
            ls = tuple(map(int,(line[1:] if delete else line).split()))
            assert ls[-1]==0
            c = ls[:-1]
            key = tuple(sorted(c))
            if delete:
                active.pop(key,None)
                continue
            ok,_ = V.propagate(assumptions=[-x for x in c])
            assert not ok,(n,line)
            n += 1
            if not c: return n,round(monotonic()-tick,2)
            V.add_clause(c)
            active[key] = c
            if n%32000==0:
                V.delete()
                V = Minisat22(bootstrap_with=C)
                for cl in active.values(): V.add_clause(cl)
    finally:
        V.delete()
    raise AssertionError("proof does not derive the empty clause")

print("certificate run",out,flush=True)
for g in (3,4,1,2,0):
    w,A = graphs[g]
    C,nv,T,O = encode(w,A)
    cnf = (f"p cnf {nv} {len(C)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in C)).encode()
    tick = monotonic()
    with Glucose4(bootstrap_with=C,with_proof=True) as S:
        S.conf_budget(460000)
        ans = S.solve_limited()
        print("graph",g+1,"CNF",nv,len(C),sha256(cnf).hexdigest(),"result",ans,
              "conflicts",S.accum_stats()["conflicts"],"seconds",round(monotonic()-tick,2),flush=True)
        if ans is None: continue
        if ans:
            model = set(S.get_model())
            order = sorted(range(33),key=lambda j:sum(O[i][j] in model for i in range(33)))
            word = [T[i] for i in order]
            result = counts(word,A)
            print("WITNESS",word,result,flush=True)
            assert result[1:]==(0,0)
            break
        trace = S.get_proof()
    proof = ("\n".join(trace)+"\n").encode()
    for ext,data in (("cnf",cnf),("drup",proof)):
        (out/f"g{g+1}.{ext}.gz").write_bytes(gzip.compress(data,compresslevel=1,mtime=0))
    print("graph",g+1,"proof SHA256",sha256(proof).hexdigest(),"bytes",len(proof),flush=True)
    del cnf,proof
    print("graph",g+1,"verified RUP additions and seconds",verify(C,trace),flush=True)
```
