```python
from functools import cache
from itertools import product
from collections import Counter
from math import comb, factorial

# A flat type consists of a lifted projected flat and one flat in each
# of the two rank-two blocks. Block singleton types retain both shared marks.
def templates(q):
    @cache
    def gb(n, k):
        if k < 0 or k > n:
            return 0
        if k == 0 or k == n:
            return 1
        return gb(n-1, k-1) + q**k * gb(n-1, k)

    # Connector: empty, C-mark, uniform-mark, extra, full.
    # Uniform: empty, shared mark, other, full.
    states = [(j, k) for j in range(5) for k in range(4)
              if (j in (2, 4)) == (k in (1, 3))]
    has = lambda j: j in (1, 4)
    offset = {(j,k): (0,1,1,1,2)[j] + (0,1,1,2)[k]
                      - int(has(j)) - int(k in (1,3))
              for j,k in states}
    L = [[(-1)**i * comb(d-i, i) for i in range(d//2+1)]
         for d in range(10)]

    def one(m, t, kernel):
        def sub(s, u, full, mult):
            if s == u or s == 0:
                return 1
            return mult.get(s, 1) if u == full else 0

        down = {}
        for j,k in states:
            down[j,k] = []
            for v,w in states:
                n = sub(v,j,4,{3:t}) * sub(w,k,3,{2:m})
                if n:
                    down[j,k].append((v,w,n))

        @cache
        def value(path, a, j, k, final=False):
            e, _ = path[-1]
            r = e + a + offset[j,k]
            if r == 0:
                assert path == ((0,False),)
                return (1,)
            out = [0] * ((r-int(final))//2+1)
            for prev in ((path, path[:-1]) if len(path)>1 else (path,)):
                f, eligible = prev[-1]
                for b in range(a+1):
                    raw = gb(a,b) * q**((a-b)*f)
                    hit = 0
                    if has(j):
                        if kernel:
                            hit = gb(a-1,b-1) * q**((a-b)*f)
                        elif eligible:
                            hit = gb(a,b) * q**((a-b)*(f-1))
                    assert 0 <= hit <= raw
                    for v,w,n in down[j,k]:
                        count = n * (hit if has(v) else raw-hit)
                        if not count:
                            continue
                        d = r - (f+b+offset[v,w])
                        if not d:
                            assert (prev,b,v,w) == (path,a,j,k)
                            continue
                        assert d > 0
                        lower = value(prev,b,v,w)
                        # F*=A^{-1}: coefficient -A_d. For the last
                        # step of H*=F*T use T_d-A_d=A_{d-1}.
                        scale = (-1 if d%2==0 else 1) * count
                        for h,c in enumerate(lower):
                            for i,u in enumerate(L[d-int(final)]):
                                out[h+i] += scale*c*u
            return tuple(out)

        ans = {}
        for mid in ((), (1,), (2,), (1,2)):
            for cut in ([len(mid)] if kernel else range(len(mid)+1)):
                path = ((0,False),) + tuple((e,i>=cut) for i,e in enumerate(mid)) + ((3,True),)
                ans[mid,cut] = value(path,4,4,3,True)
        value.cache_clear()
        return ans

    return {(m,t,k):one(m,t,k) for k in (False,True)
            for m,t in ((1,0),(2,0),(1,1),(2,1))}

def quartics(templ, sig):
    n,l,I,D = sig
    kernel = D == -1
    if kernel:
        weights = {((),0):1, ((1,),1):n, ((2,),1):l, ((1,2),2):I}
    else:
        weights = {((),0):1, ((1,),0):1, ((1,),1):n-1,
                   ((2,),0):D, ((2,),1):l-D, ((1,2),0):D,
                   ((1,2),1):n-1, ((1,2),2):I-D-(n-1)}
    assert min(weights.values()) >= 0
    def corner(m,t):
        table = templ[m,t,kernel]
        return tuple(sum(w*table[h][i] for h,w in weights.items()) for i in range(5))
    a,b,c,d = [corner(m,t) for m,t in ((1,0),(2,0),(1,1),(2,1))]
    return tuple(tuple(col) for col in
                 (a, [v-u for u,v in zip(a,b)], [v-u for u,v in zip(a,c)],
                  [z-y-x+w for w,x,y,z in zip(a,b,c,d)]))

def exhaustive(q):
    pts = [v for v in product(range(q),repeat=3)
           if next((u for u in v if u),0)==1]
    lines = [sum(1<<i for i,v in enumerate(pts) if sum(a*b for a,b in zip(v,w))%q==0)
             for w in pts]
    profiles = Counter()
    for N in range(1,(1<<len(pts))-1):
        n = N.bit_count()
        if n<3:
            continue
        sec = [N&L for L in lines if (N&L).bit_count()>=2]
        if len(sec)<=1:
            continue
        l,I = len(sec),sum(s.bit_count() for s in sec)
        profiles[n,l,I,-1] += 1
        for i in range(len(pts)):
            if N>>i&1:
                D = sum((s>>i)&1 for s in sec)
                profiles[n,l,I,D] += 1
    return profiles

def selected(q):
    return Counter({(n,l,I,D):1
                    for n,l,I in ((q+2,q+2,3*(q+1)),
                                  (2*q+1,q*q+2,2*q*q+2*(q+1)))
                    for D in (-1,2,q+1)})

def margins(g,q):
    def at(a,b):
        return sum(c*(-a)**i*b**(4-i) for i,c in enumerate(g))
    return (g[4], -at(q,1), at(q,q+2), -at(1,10), g[0])

def combined(rows,s,t):
    return tuple(a+s*b+t*c+s*t*d for a,b,c,d in zip(*rows))

def disc(g):
    e,d,c,b,a=g
    I=c*c-3*b*d+12*a*e
    J=72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    v=4*I**3-J**2
    assert v%27==0
    return v//27

def interp(values):
    out=[0]*7
    fall=[1]
    for k in range(7):
        a,r=divmod(values[0],factorial(k))
        assert not r
        for i,v in enumerate(fall):
            out[i]+=a*v
        fall=[(fall[i-1] if i else 0)-(k*fall[i] if i<len(fall) else 0)
              for i in range(len(fall)+1)]
        values=[b-a for a,b in zip(values,values[1:])]
    return out

def disc_coeffs(rows):
    by_s=[interp([disc(combined(rows,s,t)) for t in range(7)]) for s in range(7)]
    by_t=[interp(list(col)) for col in zip(*by_s)]
    assert sum(c*9**i*11**j for j,row in enumerate(by_t) for i,c in enumerate(row))==disc(combined(rows,9,11))
    return [v for row in by_t for v in row]

for q in (2,3,4,5,7,8,9,11,16,31,64,127,256,1024):
    T=templates(q)
    profiles=exhaustive(q) if q<=3 else selected(q)
    counts=Counter()
    fail_by_row=Counter()
    least=[None]*5
    first_fail=None
    unresolved=[]
    for sig,multiplicity in sorted(profiles.items()):
        rows=quartics(T,sig)
        M=[margins(g,q) for g in rows]
        for j in range(5):
            v=min(row[j] for row in M)
            least[j]=v if least[j] is None else min(least[j],v)
        counts["profiles"]+=1
        counts["marked_labeled" if q<=3 else "marked_types"]+=multiplicity
        assert min(M[0])>0, (q,sig,rows[0],M[0])
        assert all(g[0]>0 and g[4]>=0 for g in rows), (q,sig,rows)
        if all(min(row)>=0 for row in M):
            counts["cuts"]+=1
        else:
            for i,row in enumerate(M):
                for j,v in enumerate(row):
                    if v<0:
                        fail_by_row[i,j]+=1
            coeff=disc_coeffs(rows)
            if first_fail is None:
                first_fail=(sig,[min(row) for row in M],min(coeff),sum(v>0 for v in coeff))
            if min(coeff)>=0 and coeff[0]>0:
                counts["disc_positive"]+=1
            else:
                counts["disc_needs_search"]+=1
                grid=(0,1,2,3,4,6,8,12,16,24,32,64,128,256,1024,65536)
                suspect=next(((s+1,t) for s,t in product(grid,repeat=2)
                              if disc(combined(rows,s,t))<=0),None)
                unresolved.append((sig,suspect))
        if q==2 and sig in ((3,3,6,-1),(3,3,6,2)):
            print("triangle q=2; signature, rows (base, dm, dt, mixed), margins:",
                  sig,rows,M,flush=True)
    print("q",q,dict(counts),"minimum signed margins",least,
          "failed (row,cut) counts",dict(fail_by_row),"first fail",first_fail,
          "first unresolved",unresolved[:3],flush=True)
```
