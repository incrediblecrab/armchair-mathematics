```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
import numpy as np

def words(s, m, g, cap, ones=None):
    cells = [(i,j) for i in range(len(s)) for j in reversed(range(s[i]))]
    idx = {p:k for k,p in enumerate(cells)}
    steps = [(i, idx.get((i-1,j-g[i-1]),-1) if i else -1,
              idx.get((i,j+1),-1),
              -1 if ones is None else int(j < ones[i])) for i,j in cells]
    w, used, ans = [0]*len(cells), [0]*len(m), []
    def visit(k):
        if k == len(w):
            ans.append(tuple(w))
            return
        i,a,b,force = steps[k]
        lo = 0 if a<0 else w[a]+1
        hi = i if b<0 else w[b]
        if force==1: hi=0
        if force==0: lo=max(lo,1)
        for t in range(lo,hi+1):
            if used[t]>=m[t] or (t and used[t-1]<=used[t]): continue
            used[t]+=1
            w[k]=t
            visit(k+1)
            used[t]-=1
            if len(ans)==cap: return
    visit(0)
    return ans

@lru_cache(None)
def horn_lr(a,b,c):
    if any(v>w for v,w in zip(a,c)): return 0
    return len(words(tuple(w-v for v,w in zip(a,c)), b,
                     tuple(v-w for v,w in zip(a,a[1:])),2))

horn=[]
for r in range(1,8):
    S=list(combinations(range(8),r))
    p={I:tuple(I[t]-t for t in reversed(range(r))) for I in S}
    sizes={}
    for K in S: sizes.setdefault(sum(p[K]),[]).append(K)
    for I,J in product(S,repeat=2):
        for K in sizes.get(sum(p[I])+sum(p[J]),()):
            if horn_lr(p[I],p[J],p[K])==1:
                horn.append((I,J,K))
assert len(horn)==8499
def indicator(I): return [int(i in I) for i in range(8)]
A,B,C=(np.array([indicator(h[j]) for h in horn],dtype=np.int16) for j in range(3))
D=np.ascontiguousarray((A-C).cumsum(axis=1)[:,:7],dtype=np.int16)
assert D.min()==0
# slack = D*g + B*mu - C*s. A gap clipped at s[i+1] can grow
# without changing ANY base or doubled row word. Replacing such a gap
# by 64 suffices for testing whether eta=2 is attainable: D>=0 is
# integral and C*s<=24 in this search. Delta_1 is identically 2.

def cost(bits):
    r=n=0
    for b in bits:
        r=0 if b else r+1
        n+=r
    return n

@lru_cache(None)
def masks(s,cm):
    t=tuple(max(0,b-a) for a,b in zip(s,s[1:]))
    out=[]
    for z in product(range(2),repeat=7):
        g=tuple(a+b for a,b in zip(t,z))
        lg=tuple(x>0 for x in g)
        ng=tuple(x+a>b for x,a,b in zip(g,s,s[1:]))
        cl,cn=cost(lg),cost(ng)
        if sum(lg)>=4 and max(cl,cn)<=9 and cl+cm+cn<=13:
            mask=sum(v<<i for i,v in enumerate(z))
            out.append((mask,g))
    return sorted(out,key=lambda v:(v[0].bit_count(),v[0]))

def counts_array(s,w):
    i=0
    rows=[]
    for n in s:
        rows.append(tuple(w[i:i+n].count(j) for j in range(8)))
        i+=n
    return tuple(rows)

W=5
contents={}
for mid in combinations_with_replacement(range(W+1),6):
    m=(W,)+mid[::-1]+(0,)
    cm=cost(a>b for a,b in zip(m,m[1:]))
    if m[0]-m[1]<=1 and cm<=9:
        contents.setdefault(sum(m),[]).append((m,cm,B@np.array(m,dtype=np.int16)))

stats=Counter()
low=Counter()
pair_hist=Counter()
for tail in product((2,3),repeat=7):
    s=(3,)+tail
    Cs=C@np.array(s,dtype=np.int16)
    for m,cm,Bm in contents.get(sum(s),()):
        delta=tuple(sum(m[:r])-sum(s[:r]) for r in range(1,8))
        if min(delta)<2 or max(delta)<4: continue
        rhs=2+Cs-Bm
        active=rhs>0
        E,f=D[active],rhs[active]
        def eta_possible(g):
            return bool(np.all(E@np.array(g,dtype=np.int16)>=f))
        good=[]
        for mask,g0 in masks(s,cm):
            stats["binary cells"]+=1
            if any(h&mask==h for h in good): continue
            ws0=words(s,m,g0,4)
            if len(ws0)==4:
                good.append(mask)
                continue
            stats["unresolved binary cells revisited"]+=1
            movable=tuple(bool(mask&(1<<i)) for i in range(7))
            def explore(g,start,ws):
                # Descendants increment coordinates in nondecreasing order;
                # every clipped vector in the binary cell occurs exactly once.
                upper=tuple(64 if v==tail[i] or (movable[i] and i>=start)
                            else v for i,v in enumerate(g))
                if not eta_possible(upper):
                    stats["subtrees excluded by an exact Horn inequality"]+=1
                    return
                if ws is None: ws=words(s,m,g,4)
                if len(ws)==4:
                    stats["subtrees excluded by four base words"]+=1
                    return
                rep=tuple(64 if v==tail[i] else v for i,v in enumerate(g))
                if eta_possible(rep):
                    low[len(ws)]+=1
                    if len(ws)==3:
                        ar=[counts_array(s,w) for w in ws]
                        flat=[sum(a,()) for a in ar]
                        u=[a-b for a,b in zip(flat[0],flat[2])]
                        v=[a-b for a,b in zip(flat[1],flat[2])]
                        independent=any(u[i]*v[j]!=u[j]*v[i]
                                        for i,j in combinations(range(64),2))
                        prof=Counter(tuple(i for i in range(1,8)
                                           for _ in range(a[i][0])) for a in ar)
                        assert all(len(p)==2 for p in prof)
                        if independent:
                            stats["noncollinear base triples"]+=1
                            for Q in combinations([i+1 for i in range(7) if g[i]],4):
                                i,j,k,l=Q
                                match=sum(bool(prof[p] and prof[q]) for p,q in
                                          [((i,j),(k,l)),((i,k),(j,l)),((i,l),(j,k))])
                                pair_hist[match]+=1
                                if match: continue
                                s2=tuple(2*x for x in s)
                                one=(s2[0],)+tuple(int(i in Q) for i in range(1,8))
                                ds=words(s2,tuple(2*x for x in m),tuple(2*x for x in g),1,one)
                                if ds:
                                    lam=tuple(sum(rep[i:]) for i in range(8))
                                    nu=tuple(a+b for a,b in zip(lam,s))
                                    print("COUNTEREXAMPLE",lam,m,nu,"base arrays",ar,
                                          "doubled array",counts_array(s2,ds[0]),flush=True)
                                    raise SystemExit
                for i in range(start,7):
                    if movable[i] and g[i]<tail[i]:
                        explore(g[:i]+(g[i]+1,)+g[i+1:],i,None)
            explore(g0,0,ws0)
print("Width five, delta1=eta=2, first mu gap 0 or 1:",dict(stats))
print("Clipped classes permitting eta=2 with exact base count below four:",sorted(low.items()))
print("Noncollinear triples: supported quads by number of realized pairings:",sorted(pair_hist.items()))
```
