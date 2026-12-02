```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from fractions import Fraction

def field(q):
    p, rel = {4:(2,(1,1)), 8:(2,(1,1,0)), 9:(3,(1,2))}[q]
    e = len(rel)  # g^e = sum rel[i]*g^i
    ds = [tuple(x//p**i % p for i in range(e)) for x in range(q)]
    def enc(a):
        return sum((c % p)*p**i for i,c in enumerate(a))
    def mul(a,b):
        t = [0]*(2*e-1)
        for i,c in enumerate(a):
            for j,d in enumerate(b):
                t[i+j] += c*d
        for h in range(2*e-2,e-1,-1):
            for j,c in enumerate(rel):
                t[h-e+j] += t[h]*c
        return enc(t[:e])
    add = [[enc([c+d for c,d in zip(a,b)]) for b in ds] for a in ds]
    m = [[mul(a,b) for b in ds] for a in ds]
    assert all(len(set(row)) == q for row in m[1:])
    return p, add, m

def prepare(q):
    p, add, m = field(q)
    @lru_cache(None)
    def spaces(n,k):
        result = []
        for piv in combinations(range(n),k):
            free = [(i,j) for i,c in enumerate(piv)
                    for j in range(c+1,n) if j not in piv]
            a = [[int(j==c) for j in range(n)] for c in piv]
            for vals in product(range(q),repeat=len(free)):
                for (i,j),v in zip(free,vals):
                    a[i][j] = v
                result.append(tuple(map(tuple,a)))
        return result

    levels = [spaces(4,s) for s in range(5)]
    idx = [{v:i for i,v in enumerate(lev)} for lev in levels]
    down = []
    for s,lev in enumerate(levels):
        lists = []
        for W in lev:
            if s==4:
                lists.append([range(len(levels[t])) for t in range(s)])
                continue
            sub = [(0,)] if s else []
            if s>=2:
                lift = {}
                for (u,) in spaces(s,1):
                    v = [0]*4
                    for c,w in zip(u,W):
                        if c:
                            v = [add[b][m[c][z]] for b,z in zip(v,w)]
                    lift[u] = tuple(v)
                for t in range(1,s):
                    sub.append(tuple(idx[t][tuple(lift[u] for u in L)]
                                     for L in spaces(s,t)))
            lists.append(sub)
        down.append(lists)
    rats = [all(c<p for c in v) for (v,) in levels[1]]
    assert sum(rats)==(p**4-1)//(p-1)
    return p,add,m,levels,down,rats

def orbit_reps(q,add,m,k):
    pool = set(combinations(range(q),k))
    reps = []
    while pool:
        D = min(pool)
        reps.append(D)
        pool.difference_update(tuple(sorted(add[m[a][v]][b] for v in D))
                               for a in range(1,q) for b in range(q))
    return reps

def orientation(data,lam):
    p,add,m,levels,down,rats = data
    horiz = [[all(add[v[0]][m[lam][v[1]]]==0 for v in W)
              for W in lev] for lev in levels]
    dims = {(p**j-1)//(p-1):j for j in range(5)}
    rd, transverse = [], []
    for s,lev in enumerate(levels):
        ar, tr = [], []
        for i in range(len(lev)):
            lines = () if s==0 else (i,) if s==1 else down[s][i][1]
            rr = [j for j in lines if rats[j]]
            ar.append(dims[len(rr)])
            tr.append(any(not horiz[1][j] for j in rr))
        rd.append(ar)
        transverse.append(tr)
    return horiz,rd,transverse

def flat_types(q,k,data,orient):
    p,_,_,levels,down,_ = data
    horiz,rd,transverse = orient
    @lru_cache(None)
    def gauss(a,b):
        if b==0 or a==b:
            return 1
        return gauss(a-1,b-1)+p**b*gauss(a-1,b)
    # P[i][j] counts strict lower flats of type j per flat of type i.
    P = [{j:gauss(a,j) for j in range(a)} for a in range(5)]
    rank = list(range(5))
    ids = []
    for s,lev in enumerate(levels):
        types, lookup = [], {}
        for i,W in enumerate(lev):
            h = horiz[s][i]
            if not h and k==1 and not transverse[s][i]:
                types.append(-1)
                continue
            a = rd[s][i]
            cnt = Counter({j:gauss(a,j) for j in range(a+1)})
            for t,subs in enumerate(down[s][i]):
                full = q**(s-t)
                sliced = k*q**(s-t-1)
                for j in subs:
                    b = ids[t][j]
                    if b!=-1:
                        cnt[b] += full if h or not horiz[t][j] else sliced
            key = tuple(sorted(cnt.items()))
            if key not in lookup:
                lookup[key] = len(P)
                P.append(dict(key))
                rank.append(s+1)
            types.append(lookup[key])
        ids.append(types)
    assert ids[4]==[len(P)-1]
    assert sum(n for j,n in P[-1].items() if rank[j]==1)==(p**4-1)//(p-1)+k*q**3
    return rank,P

def gamma_from_flags(rank,P):
    flags = []
    for row in P:
        f = [1]+[0]*15
        for j,n in row.items():
            if rank[j]:
                bit = 1<<(rank[j]-1)
                for mask,v in enumerate(flags[j]):
                    if v:
                        f[mask|bit] += n*v
        flags.append(f)
    beta = flags[-1][:]
    for b in (1,2,4,8):
        for mask in range(16):
            if mask&b:
                beta[mask] -= beta[mask^b]
    return beta[15], beta[14]+beta[13]+beta[11], beta[10]

def verify_inversion(rank,P,A,B,C):
    # Upper endpoint indexes rows, so chi^rev is Z times (Z^{-1})^rev.
    M = []
    for i,row in enumerate(P):
        mu = Counter({i:1})
        for j,n in row.items():
            for b,c in M[j].items():
                mu[b] -= n*c
        M.append({b:c for b,c in mu.items() if c})
    for x in (0,2,3,4,5):
        h = []
        mr = [{j:c*x**(rank[i]-rank[j]) for j,c in row.items()}
              for i,row in enumerate(M)]
        for i,row in enumerate(P):
            chi = Counter(mr[i])
            for w,n in row.items():
                for j,c in mr[w].items():
                    chi[j] += n*c
            assert chi.pop(i)==1
            v = int(i==0)
            for j,c in chi.items():
                z,rem = divmod((-1)**(rank[i]-rank[j])*c,x-1)
                assert rem==0
                v += z*h[j]
            h.append(v)
        assert h[-1]==A*(1+x)**4+B*x*(1+x)**2+C*x*x
    return True

for q,ks in ((4,(1,2,3)),(9,range(1,9)),(8,(4,))):
    data = prepare(q)
    p,add,m = data[:3]
    orbits = [orbit_reps(q,add,m,k) for k in ks]
    print("q =",q,"|D| and affine-orbit counts:",[(k,len(o)) for k,o in zip(ks,orbits)],flush=True)
    results = []
    for lam in (0,p):
        orient = orientation(data,lam)
        print("lambda =",lam,"parallel rational directions =",sum(
            a and b for a,b in zip(data[-1],orient[0][1])),flush=True)
        for k in ks:
            rank,P = flat_types(q,k,data,orient)
            A,B,C = gamma_from_flags(rank,P)
            assert verify_inversion(rank,P,A,B,C)
            delta = B*B-4*A*C
            R = Fraction(B*B,4*A*C)
            old = (q+1)**2*A-q*q*(q+1)*B+q**4*C
            print(" k,A,B,C,delta,old_separator_numerator =",k,A,B,C,delta,old,flush=True)
            results.append((R,lam,k))
    print("min/max R (ratio,lambda,k):",min(results),max(results),flush=True)
```
