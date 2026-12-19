```python
from itertools import product
from math import gcd
from functools import reduce, cache

# Prove or disprove the observed interval shape for the entire P^n Q^m
# family by exact polyhedral induction.  A coset is represented by g(1,0).
P,Q = 'babc','bacbac'
dirs = ((1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1),(1,1),(-1,-1))

def hull(m,n,p):
    R,D = 2*(m+n)-2, 2*n+4*m-1
    even = dict(zip(dirs,(R+2,R,R+1,R-1+2*(n==0),D,D-2*(n==0),D,D-2)))
    return {d:even[d if not p else d[::-1]] for d in dirs}

def maps(w):
    # (A,B,C,D,H,K) denotes (Au+Bv+H,Cu+Dv+K).
    S={(1,0,0,1,0,0)}
    for g in reversed(w):
        def step(z):
            a,b,c,d,h,k=z
            if g=='a': return -a,-b,c,d,2-h,k
            if g=='b': return c,d,a,b,k,h
            return a,b,-c,-d,h,-k
        S |= {step(z) for z in S}
    return sorted(S)

def base():
    found={(a+h,c+k) for a,b,c,d,h,k in maps(Q)}
    target={(x,y) for x in range(-2,4) for y in range(-2,4)
            if (x+y)%2 and all(u*x+v*y<=l for (u,v),l in hull(1,0,x%2).items())}
    assert found==target
    return len(found)

# Integer necessary conditions via Fourier-Motzkin: True means proved empty.
# No conclusion will be drawn from a nonempty relaxation.
def empty(rows):
    while True:
        D={}
        for *vec,k in rows:
            g=reduce(gcd,vec,0)
            if not g:
                if k<0: return True
                continue
            key=tuple(t//g for t in vec)
            val=k//g
            D[key]=min(D.get(key,val),val)
        if not D: return False
        rows=[v+(k,) for v,k in D.items()]
        def score(i):
            return sum(r[i]>0 for r in rows)*sum(r[i]<0 for r in rows)
        i=min(range(len(rows[0])-1),key=score)
        pairs=[(r[i],r[:i]+r[i+1:]) for r in rows]
        pos=[r for r in pairs if r[0]>0]
        neg=[r for r in pairs if r[0]<0]
        rows=[v for c,v in pairs if not c]
        rows += [tuple(c*b-e*a for a,b in zip(v,f)) for c,v in pos for e,f in neg]

def case(name,block,pars,p):
    # Variables are X,Y,M,N with x=2X+p,y=2Y+1-p, M,N>=0.
    # pars gives old and new (m,n) as affine functions on the whole quadrant.
    def rhs(M,N,z):
        (m,n),(mm,nn)=pars(M,N)
        if z is None:
            b=hull(mm,nn,p)
        else:
            a,b0,c,d,h,k=z
            old=hull(m,n, p if a else 1-p)
            b={(u,v):old[(a*u+c*v,b0*u+d*v)]+u*h+v*k for u,v in dirs}
        return tuple((b[(u,v)]-u*p-v*(1-p))//2 for u,v in dirs)

    def form(z):
        f=rhs(0,0,z)
        fm,fn=rhs(1,0,z),rhs(0,1,z)
        # All undivided slopes in hull are even; normalization above
        # therefore leaves the right sides affine with these exact slopes.
        return tuple((u,v,k-a,k-b) for (u,v),k,a,b in zip(dirs,f,fm,fn)),f

    normals,target=form(None)
    boxes=set()
    for z in maps(block):
        r,b=form(z)
        assert r==normals and all(a<=c for a,c in zip(b,target))
        boxes.add(b)
    boxes=[b for b in boxes if not any(b!=c and all(i<=j for i,j in zip(b,c)) for c in boxes)]
    # For every image box, a hypothetical hole must violate at least one
    # tightened facet by an integer >=1. This exhausts the complement.
    clauses=[[(i,-k-1) for i,(k,t) in enumerate(zip(b,target)) if k<t] for b in boxes]
    clauses.sort(key=len)
    start=tuple(r+(t,) for r,t in zip(normals,target))+((0,0,-1,0,0),(0,0,0,-1,0))
    leaves=0
    def prove(j,extra):
        nonlocal leaves
        if empty(start+extra):
            leaves+=1
            return True
        if j==len(clauses):
            print('unresolved relaxation',name,p,extra,flush=True)
            return False
        return all(prove(j+1,extra+(tuple(-a for a in normals[i])+(k,),))
                   for i,k in clauses[j])
    ok=prove(0,())
    print(name,'parity',p,'maximal image boxes',len(boxes),'empty branches',leaves,'covered',ok)
    return ok

print('Q base cosets',base())
ok=True
for name,block,pars in (
    ('Q-axis m -> m+1',Q,lambda M,N:((M+1,0),(M+2,0))),
    ('first P',P,lambda M,N:((M+1,0),(M+1,1))),
    ('further P',P,lambda M,N:((M+1,N+1),(M+1,N+2)))):
    for p in (0,1):
        ok=case(name,block,pars,p) and ok
print('uniform polygon identity certified:',ok)

# Independent exact chord counts from the proposed polygons. A diagonal
# reflection changes coordinate parity; an axial reflection preserves it.
def chords(m,n,j,i):
    x,y=1-2*i,2*(i+j)
    B=[hull(m,n,p) for p in (0,1)]
    def line(x0,y0,dx,dy,p):
        lo,hi=-10**10,10**10
        for (u,v),k in B[p].items():
            c=u*dx+v*dy
            r=k-u*x0-v*y0
            if c>0: hi=min(hi,r//c)
            elif c<0: lo=max(lo,-((-r)//c))
            elif r<0: return 0
        return max(0,hi-lo+1)
    return (line(x,y,2,0,1)-1,line(x,y,0,2,1)-1,
            line(x+1,y+1,2,2,0),line(x+1,y-1,2,-2,0))

mins={}
for m in range(1,13):
    for n in range(13):
        for i,j in product(range(1,m+1),range(n+1)):
            h,v,d,s=chords(m,n,j,i)
            q=2+h+v+d+s-4*n-6*m
            if n==0:
                assert q==2*(m-i)
            else:
                N,D=n+m,n+2*m
                assert h>=2*m-1 and v==2*N-1 and s==D
                assert d==min(2*N-2*i-j,D-((2*i+j-D)%2))
            if (j,i)!=(n,m):
                assert q>0
                mins[n==0]=min(q,mins.get(n==0,q))
print('proper-pair minimum q on degree cross-check grid, keyed by n==0:',mins)
```
