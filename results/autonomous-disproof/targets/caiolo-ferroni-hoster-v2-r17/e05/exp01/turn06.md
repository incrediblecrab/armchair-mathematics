```python
from functools import cache
from math import comb
from fractions import Fraction
from time import monotonic

# Use the actual projective gamma polynomial of rank r-1, not its
# q=infinity limit, to propose common separators. Isolate recursively
# using only integer signs, avoiding companion-matrix root estimates.
B = 1 << 36
R = 64

def signatures(q):
    N=q*(q+1)
    return ([(q*(q-k), N*int(k==0), N*int(k<=1), 0, 0)
             for k in (0,1,2,q)] +
            [(q*q,N,N,-1,2), (q*q-1,q*q-1,N,0,1)] +
            [(q*q-k,q-1+q*(q-k),N-1,0,1-k) for k in (2,q)])

def run(q):
    @cache
    def gb(n,k):
        if not k or k==n: return 1
        return gb(n-1,k-1)+q**k*gb(n-1,k)

    H=[(1,)]
    G=[(1,)]
    prev=[]
    bad_pg=[]; bad_hull=[]; purest=[]; rescued=[]
    for r in range(1,R+1):
        diff=[0]*(r+1)
        for j in range(r-1):
            a=gb(r,j)*q**comb(r-j,2)
            for i,b in enumerate(H[j]):
                y=a*b
                diff[i+1]+=y
                diff[i+r-j]-=y
        h=[]; a=0
        for b in diff[:-1]:
            a+=b; h.append(a)
        h[0]+=q**comb(r,2)
        assert h==h[::-1]
        H.append(h)
        g=[]; d=(r-1)//2
        for i in range(d+1):
            g.append(h[i]-sum(b*comb(r-1-2*j,i-j) for j,b in enumerate(g)))
        G.append(g)
        # Numerator in the coordinate s=-t/q=y/B.
        def prep(g):
            return [a*(-q)**i*B**(d-i) for i,a in enumerate(g)][::-1]
        def ev(p,y):
            v=0
            for b in p: v=v*y+b
            return v
        def sg(v): return (v>0)-(v<0)
        pg=prep(g)
        if r>=5:
            D=(q-1)**(r-3); vs=[]
            for m,e,b,c,k in signatures(q):
                v=g[:]
                for n,z,w in ((r-1,-q-1-D*m,0),(r-2,1+D*e,-1-D*b),
                              (r-3,D*c,D*k)):
                    for i,u in enumerate(G[n]):
                        v[i]+=u*z
                        if w: v[i+1]+=u*w
                assert v[0]>0 and v[-1]>0
                vs.append(prep(v))
            tests=prev[:d-1]
            wrong=[(j,[k for k,p in enumerate(vs) if
                       sg(ev(p,y))!=(-1)**j]) for j,y in enumerate(tests,1)]
            wrong=[a for a in wrong if a[1]]
            if wrong: bad_hull.append((r,wrong))
            elif r in (25,36,64):
                purest.append((r,[str(Fraction(y,B).limit_denominator(10**6))
                                   for y in tests[:2]]))
        if not d: continue
        divs=prev[:d-1]
        if any(sg(ev(pg,y))!=(-1)**j for j,y in enumerate(divs,1)):
            bad_pg.append(r)
            break
        right=max(B,2*divs[-1]) if divs else B
        while sg(ev(pg,right))!=(-1)**d:
            right=2*right+1
        ends=[0]+divs+[right]
        roots=[]
        for i,(l,h) in enumerate(zip(ends,ends[1:])):
            assert sg(ev(pg,l))==(-1)**i and sg(ev(pg,h))==(-1)**(i+1)
            while h-l>1:
                m=(l+h)//2; s=sg(ev(pg,m))
                if not s:
                    l=h=m; break
                if s==(-1)**i: l=m
                else: h=m
            roots.append((l+h)//2)
        if r>=5 and wrong:
            # At exact PG gap midpoints, or by bisection near each
            # individual vertex's roots, try to rescue a failed divider.
            sep=[]
            for i in range(d-1):
                lo=roots[i]+1; hi=roots[i+1]-1; want=(-1)**(i+1)
                def good(y): return all(sg(ev(p,y))==want for p in vs)
                hit=next((y for j in range(1,64)
                          if good(y:=lo+(hi-lo)*j//64)),None)
                if hit is None: break
                sep.append(hit)
            if len(sep)==d-1: rescued.append(r)
        prev=roots
    gb.cache_clear()
    return bad_pg,bad_hull,rescued,purest

start=monotonic()
for q in (2,3,4,5,7,8,9,11,13,16,17,25,29,49,53,97,257,1009):
    bad,wrong,rescued,hits=run(q)
    print("q",q,"PG induction failures",bad,"raw separator failing ranks",
          [r for r,z in wrong],"rescued",rescued,
          "first unresolved",next(((r,z[:2]) for r,z in wrong if r not in rescued),None),
          "sample (display only)",hits,"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>210: break
```
