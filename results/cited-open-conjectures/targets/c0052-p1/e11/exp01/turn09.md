```python
from collections import Counter
from functools import lru_cache
from math import comb, factorial, gcd
from time import monotonic
import sympy as sp

# Close the gaps below the previously certified long-word thresholds.
# A box fixes (#singletons,#doubletons) separately in consecutive segments.
# The commutator bounds every coefficient by sorting EACH segment in the
# two directions. Split a failed box by its first subsegment's doubleton count.
def cover(d, e, limit, seconds):
    H = 2*d + 2*e
    nmax = 2*limit
    K = (factorial(nmax+2)*16).bit_length()
    cell = (1 << K)-1
    stride = H+4
    cap = (1 << (K*(H*stride+H+1)))-1
    locations = [(h,b,K*(h*stride+b)) for h in range(H+1) for b in range(h+1)]
    bm = [sum(cell << off for h,b,off in locations if (b >> j)&1)
          for j in range(H.bit_length())]
    cm = [sum(cell << off for h,b,off in locations if ((h-b) >> j)&1)
          for j in range(H.bit_length())]

    def derivs(F):
        return (sum((F&m)<<j for j,m in enumerate(bm)),
                sum((F&m)<<j for j,m in enumerate(cm)))

    def one(n,F,B,C):
        return ((B >> K) + (C << K) + (F << (K*(stride+1))) +
                ((n*F-B-C) << (K*(2*stride+1)))) & cap

    def step(n,F,r):
        B,C = derivs(F)
        G = one(n,F,B,C)
        if r==1:
            return G
        J = one(n+1,G,*derivs(G))
        J += B+C + (F << (K*stride))
        J += (((n+1)*F-B) << (K*(2*stride+2))) + ((n*F-C) << (K*2*stride))
        return (J & cap) >> 1

    @lru_cache(maxsize=3000)
    def state(w):
        if w==1:
            return 1
        u = w >> 1
        return step(u.bit_length()+u.bit_count()-2, state(u), 1+(w&1))

    F,n = 1,0
    for r in (1,2,1,2,2,1,1,2):
        assert (step(n+2,step(n,F,2),1)-step(n+1,step(n,F,1),2)
                == (((n+1)*F << (K*(2*stride+1))) & cap))
        F,n = step(n,F,r),n+r

    def trim(f):
        i=len(f)
        while i and not f[i-1]:
            i-=1
        return f[:i]

    def primitive(f):
        z=gcd(*f)
        return tuple(v//z for v in f) if z!=1 else f

    def strict(f,g):
        # If equal-degree, the roots of f start first. Otherwise f surrounds g.
        if not g or len(f)-len(g) not in (0,1):
            return False
        f,g=primitive(f),primitive(g)
        while len(g)>1:
            a,b=f[-1],g[-1]
            m=len(g)-1
            if len(f)==len(g):
                R=tuple(b*f[j]-a*g[j] for j in range(m))
            else:
                c=b*f[-2]-a*g[-2]
                R=tuple(c*g[j]+(a*b*g[j-1] if j else 0)-b*b*f[j]
                        for j in range(m))
            if R[-1]<=0:
                return False
            f,g=g,primitive(R)
        return True

    @lru_cache(maxsize=6000)
    def slices(w):
        F=state(w)
        return tuple(trim(tuple((F >> (K*(q*stride+b))) & cell
                                for b in range(e,q+1,2))) for q in (H,H-1))

    @lru_cache(maxsize=256)
    def sturm(f):
        if not f:
            return 0
        p=sp.Poly.from_list(f[::-1],sp.Symbol("t"),domain=sp.QQ)
        nr=0
        for g,m in p.sqf_list()[1]:
            S=g.sturm()
            plus=[h.LC()>0 for h in S]
            minus=[s if h.degree()%2==0 else not s for h,s in zip(S,plus)]
            var=lambda v:sum(a!=b for a,b in zip(v,v[1:]))
            nr+=m*(var(minus)-var(plus))
        return nr

    def bounds(segs):
        lo=hi=1
        for a,b in segs:
            lo=(lo << (a+b)) + (1<<b)-1
            hi=(hi << (a+b)) + (((1<<b)-1)<<a)
        return lo,hi

    def pair(E,O):
        return strict(O,E) if e else strict(E,O)

    def test(lo,hi):
        L,U=slices(lo),slices(hi)
        if L==U:
            E,O=L
            if E and O:
                if pair(E,O):
                    return True
                full=tuple(sum(f[j] for f in L if len(f)>j)
                           for j in range(max(map(len,L))))
                print("EXACT PAIR EXCEPTION",bin(lo)[3:],L,
                      "full slice",full,"Sturm/degree",sturm(full),len(full)-1,flush=True)
                raise ArithmeticError
            h=E or O
            assert not h or sturm(h)==len(h)-1,(lo,h)
            return True
        V=[]
        for f,g in zip(L,U):
            if not f or len(f)!=len(g):
                return False
            assert all(x<=y for x,y in zip(f,g))
            # On the whole negative axis the checkerboard vertices bound the row.
            V.append([tuple((g if (j+k)%2 else f)[j] for j in range(len(f)))
                      for k in (0,1)])
        return all(pair(E,O) for E in V[0] for O in V[1])

    stats=Counter()
    deadline=monotonic()+seconds

    def visit(segs,vol):
        stats["visited"]+=1
        if stats["visited"]%128==0 and monotonic()>deadline:
            raise TimeoutError
        lo,hi=bounds(segs)
        if test(lo,hi):
            stats["boxes"]+=1
            stats["words"]+=vol
            return
        assert lo!=hi
        offset=0
        candidates=[]
        for i,(a,b) in enumerate(segs):
            if a*b:
                # Earlier swaps change the total scale more: their relative
                # effect on the untruncated tree total is O((offset+1)^-2).
                candidates.append((a*b/((offset+2)*(offset+a+2*b+2)),i))
            offset+=a+2*b
        _,i=max(candidates)
        a,b=segs[i]
        m=a+b
        cut=max(1,(m+1)//3) if m>=6 else m//2
        old=comb(m,b)
        assert vol%old==0
        for j in range(max(0,cut-a),min(b,cut)+1):
            aa,bb=cut-j,j
            v=vol//old*comb(cut,bb)*comb(m-cut,b-bb)
            visit(segs[:i]+((aa,bb),(a-aa,b-bb))+segs[i+1:],v)

    last=expected=0
    try:
        for B in range(1,limit+1):
            for b in range(B+1):
                n=B+b
                if n%2==e and n//2>=d:
                    vol=comb(B,b)
                    visit(((B-b,b),),vol)
                    expected+=vol
            assert stats["words"]==expected
            last=B
            if B%5==0 or B==limit:
                print("d,e,blocks,words,boxes:",d,e,B,expected,stats["boxes"],flush=True)
    except TimeoutError:
        print("budget; last completed block count, partial stats:",last,dict(stats),flush=True)
    else:
        print("FINITE GAP CLOSED: d, parity, blocks, exact word and box counts:",
              d,e,last,stats["words"],stats["boxes"],flush=True)
    state.cache_clear()
    slices.cache_clear()

for args in ((4,1,31,110),(5,0,34,90),(5,1,47,65)):
    cover(*args)
```
