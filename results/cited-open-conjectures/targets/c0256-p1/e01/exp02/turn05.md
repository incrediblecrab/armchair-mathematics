```python
from itertools import combinations_with_replacement as cwr, permutations
from functools import lru_cache
from math import gcd
from threading import Timer
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

tilings = [(h,96//h) for h in (4,1,2,8,16,32)]
profiles = set()
for seed in ((1,1,1),(3,3,3),(1,5,5),(3,3,7),(5,5,5),(7,7,7)):
    for x,y,z in permutations(seed):
        sums = (x+y,x+z,y+z,x+y+z)
        assert all(t%8 for t in sums)
        profiles.add(tuple(t//8 for t in sums))

def bands(H,D,N):
    L=N//H
    q,p=divmod(L,D)
    certificates=[]
    for suffix in (False,True):
        s=D-p if suffix else p
        w=q if suffix else q+1
        K=H*s
        assert K in (32,64)
        T=np.array(list(cwr(range(K),3)),dtype=np.int64).T
        def mapping(t):
            g,v=t//s,t%s
            return (H-1-g,p+v) if suffix else (g,v)
        def carry(*v):
            return len(v)-1-sum(v)//s if suffix else sum(v)//s
        for I in ((0,1),(0,2),(1,2),(0,1,2)):
            b,r=mapping(T[list(I)])
            c=carry(*(T[i]%s for i in I))
            B,R=mapping(sum(T[i] for i in I)%K)
            assert np.all((b.sum(0)+c)%H==B)
            assert np.all((r.sum(0)-c*p)%D==R)
        a,b,c=np.array(list(cwr(range(s),3)),dtype=np.int64).T
        P,Q,R,S=carry(a,b),carry(a,c),carry(b,c),carry(a,b,c)
        if L>12*D:
            assert set(zip(P,Q,R,S))<=profiles
        else:
            if suffix:
                a,b,c=a+p,b+p,c+p
            ok=np.zeros(len(a),dtype=bool)
            for i in range(w):
                x=a+i*D
                for j in range(w):
                    y=b+j*D
                    lo=np.maximum(0,np.maximum.reduce((Q*L-x,R*L-y,S*L-x-y)))
                    hi=np.minimum(L-1,np.minimum.reduce(((Q+1)*L-1-x,
                                  (R+1)*L-1-y,(S+1)*L-1-x-y)))
                    ok |= ((x+y)//L==P) & (lo+(c-lo)%D<=hi)
            assert ok.all(), (H,D,N,suffix,int(ok.sum()),len(ok))
        certificates.append((K,w))
    assert sum(k*w for k,w in certificates)==N
    assert sum((5*k//8)*w for k,w in certificates)==5*N//8
    return certificates

for H,D in tilings:
    print("BANDS",H,D,[(N,bands(H,D,N)) for N in (512,1024,2048,4096)],
          flush=True)

# A cyclic 32-column of weight 21 has 11 zeros; the gaps after
# them sum to 21, so exactly one gap has length 1 and ten have length 2.
bits="01"+"011"*10
rots={bits[i:]+bits[:i] for i in range(32)}
assert all(v.count("1")==21 and "111" not in v+v for v in rots)
print("order-32 maximum no-111 columns",len(rots),
      "compatible with forced blocks 1 and 2 in column zero",
      sum(v[0]=="0" and v[1:3]=="11" for v in rots),flush=True)

def addbound(F,top,V,k):
    if k<0:
        F.append([])
    elif k<len(V):
        enc=CardEnc.atmost(V,bound=k,top_id=top,encoding=EncType.cardnetwrk)
        F.extend(enc.clauses)
        top=max(top,enc.nv)
    return top

def limited(s,end,assume=()):
    if end<=monotonic():
        return None
    t=Timer(max(.001,end-monotonic()),s.interrupt)
    t.start()
    try:
        return s.solve_limited(assumptions=list(assume),expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def nodouble(N):
    sizes=[N>>(i+1) for i in range(1,N.bit_length()-1)]
    @lru_cache(None)
    def tail(i,cap):
        if i==len(sizes):
            return 0
        return max(j+tail(i+1,(sizes[i]-j)//2)
                   for j in range(min(sizes[i],cap)+1))
    # Prop. 2 eliminates larger odd counts. Diagonal odd cubes imply
    # |A intersect L1| <= N/2-o, and absent even doubled pairs bound the tail.
    return max(o+tail(0,N//2-o) for o in range(N//3+1))

def finite(N,H,D,budget,full=False):
    end=monotonic()+budget
    L=N//H
    V=[1+i//L*min(D,L)+(i%L)%D for i in range(N)]
    B=max(V)
    ev,od=V[::2],V[1::2]
    evs=sorted(set(ev))
    overlap=bool(set(ev)&set(od))
    W=5*N//8+1
    assert nodouble(N)<W
    def edge(a,b,c):
        return tuple(sorted({V[i%N] for i in (a,b,c,a+b,a+c,b+c,a+b+c)}))
    def clauses(E):
        return [[-v for v in e] for e in sorted(E,key=lambda e:(len(e),e))]
    EF=clauses({edge(a,b,c) for a,b,c in cwr(range(0,N,2),3)})
    mix=set()
    for a in range(N):
        for b in range(N):
            if (a|b)&1:
                mix.add(edge(a,a,b))
                mix.add(edge(a,3*a,b))
    OF=clauses(mix)
    del mix
    # At 128 the subgroup bound is turn 2's unrestricted 64 result.
    # At 256 use the unrestricted 128 result (published if this run times out).
    high=5*N//16
    summary=[]
    for k in range(W-N//3,high+1):
        o=W-k
        stop=monotonic()+max(0.,end-monotonic())/(high+1-k)
        F=EF.copy()
        top=addbound(F,B,ev,k)
        top=addbound(F,top,[-v for v in ev],len(ev)-k)
        top=addbound(F,top,V[::4],5*N//32)
        good,forbid=set(),set()
        for x in range(2,N,2):
            g=gcd(x,N)
            key=tuple(sorted({V[x],V[2*x%N]}))
            if (g//2)*(2*(N//g)//3)<o:
                forbid.add(key)
            elif not full or g==x:
                good.add(key)
        F.extend([[-v for v in key] for key in sorted(forbid)])
        branch=[]
        for key in sorted(good-forbid):
            top+=1
            branch.append(top)
            F.extend([[-top,v] for v in key])
        F.append(branch)
        G=OF.copy()
        addbound(G,B,[-v for v in od],len(od)-o)
        count=cuts=0
        status="UNKNOWN"
        with Minisat22(bootstrap_with=F) as m, Minisat22(bootstrap_with=G) as s:
            while monotonic()<stop:
                res=limited(m,stop)
                if res is not True:
                    if res is False:
                        status="UNSAT"
                    break
                M=set(m.get_model())
                E={v for v in evs if v in M}
                assert sum(v in E for v in ev)==k
                count+=1
                assumptions=([v if v in E else -v for v in evs]
                             if overlap else sorted(E))
                while monotonic()<stop:
                    res=limited(s,stop,assumptions)
                    if res is None:
                        break
                    if res is False:
                        core=s.get_core() or []
                        m.add_clause([-v for v in core])
                        break
                    O=set(s.get_model())
                    mask=E | {v for v in set(od)-set(evs) if v in O}
                    A=[i for i in range(N) if V[i] in mask]
                    T=set(A)
                    assert len(A)>=W
                    bad=set()
                    for a,b in cwr(A,2):
                        if (a+b)%N not in T:
                            continue
                        for c in A:
                            if c>=b and all(t%N in T for t in (a+c,b+c,a+b+c)):
                                bad.add(edge(a,b,c))
                        if len(bad)>=160:
                            break
                    if not bad:
                        print("COUNTEREXAMPLE",N,H,D,"size",len(A),
                              "contained unordered generator triples",0,
                              "selected cells zero based",sorted(v-1 for v in mask),
                              "A",A,flush=True)
                        return "SAT"
                    for e in bad:
                        s.add_clause([-v for v in e])
                    cuts+=len(bad)
                if res is None:
                    break
        summary.append((k,status,count,cuts))
    print("FINITE",N,H,D,"no-even-double bound",nodouble(N),
          "(even size,status,master models,lazy edges)",summary,flush=True)
    return "UNSAT" if all(r[1]=="UNSAT" for r in summary) else "UNKNOWN"

ref=finite(128,1,128,55,True)
for H,D in tilings:
    finite(256,H,D,27)
if ref=="UNKNOWN":
    for H,D in tilings[:2]:
        finite(128,H,D,22)
```
