```python
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod
from fractions import Fraction
from time import monotonic

# A uniform certificate for the F9 changes when the six marked edges are
# present. Absorb ALL local points, including those edges, into a single
# simple rank-3 matroid N. Its intersection with any old graphic span
# is controlled by the partition of the marks. This method uses no
# interpolation in pencil sizes or in the number of transversal triples.
h = 71
r = h+3
W = 1800
X = 1 << W
p0 = (0,1,2,3)
P = [p for p in product(range(4),repeat=4) if not p[0] and
     all(p[i]<=1+max(p[:i]) for i in range(1,4))]
roots = [p for p in P if max(p)==2]
planes = [p for p in P if max(p)==1]
def ref(p,q):
    return all(p[i]!=p[j] or q[i]==q[j] for i,j in combinations(range(4),2))

@cache
def ways(b,h,k,clique):
    if k<0 or k>h: return 0
    if not clique: return comb(h,k)*b**(h-k)
    if not h: return 1
    return (b+k)*ways(b,h-1,k,True)+ways(b,h-1,k-1,True)

def gamma(val):
    c=[]
    for i in range(r):
        a=val % X
        if a>X//2: a-=X
        c.append(a)
        val=(val-a)//X
    assert val==0 and c==c[::-1]
    g=[]
    for i in range((r-1)//2+1):
        g.append(c[i]-sum(a*comb(r-1-2*j,i-j) for j,a in enumerate(g)))
    return tuple(g)

def sign(g,p,q):
    a,b=g[-1],1
    for v in reversed(g[:-1]):
        b*=q; a=b*v-p*a
    return (a>0)-(a<0)
def sep(gs):
    out=[Fraction(0)]; want=-1
    assert all(g[0]>0 for g in gs)
    for e in range(-130,21):
        for i in range(32,64):
            p,q=i<<max(0,e),32<<max(0,-e)
            if all(sign(g,p,q)==want for g in gs):
                out.append(Fraction(p,q)); want=-want
                if len(out)==len(gs[0]): return out
    return out

def test(b,clique):
    # Of the four marked vertices, exactly the first b are adjacent to
    # every unmarked vertex. All unmarked vertices form a clique or coclique.
    def touched(p): return len(set(p[:b]))
    @cache
    def allowed(C):
        # Flag count in the subposet with local component restricted to
        # bottom, top, and the specified chain C. A local face S forces
        # the marked partition p(S): i~j iff the root e_i-e_j lies in S.
        # Its total corank, with a unmarked free blocks, is a+3-rank(S).
        levels=((0,b),)+C+((3,1),)
        U={}
        for i in reversed(range(len(levels))):
            ri,_=levels[i]
            for a in range(h+1):
                d=a+3-ri
                v=[0]*d
                for j in range(i,len(levels)):
                    rj,bj=levels[j]
                    for k in range(a+int(j!=i)):
                        v[k+3-rj]+=ways(bj,a,k,clique)*U[j,k]
                acc=sum((v0<<(W*(d-e+1)))-v0 for e,v0 in enumerate(v) if v0)
                U[i,a]=(1<<(W*d))-acc//(X-1)
        return (-1)**r*U[0,h]
    base=allowed(())
    @cache
    def single(i,bi):
        return allowed(((i,bi),))-base
    @cache
    def flag(bi,bj):
        return allowed(((1,bi),(2,bj)))-single(1,bi)-single(2,bj)-base
    # Inclusion-exclusion now counts flags by their strict nontrivial
    # local projection: empty, one point, one line, or incident point-line.
    init=(base+sum(single(1,touched(p)) for p in roots)
          +sum(single(2,touched(q)) for q in planes)
          +sum(flag(touched(p),touched(q)) for p in roots for q in planes if ref(p,q)))
    g0=gamma(init)
    assert g0[0]==6*(prod(range(b,b+h)) if clique else b**h)
    newpt=single(1,b)
    # When inserting a new local point, an old line through it gains one
    # flag. A new line is generated with ONE old point (marked root or
    # non-root), and adds a line and two flags. These increments exhaust
    # all possibilities without assuming genericity of the new point.
    inc={flag(b,touched(q)) for q in P}
    # A line cannot contain the full rank-three root arrangement.
    inc={flag(b,touched(q)) for q in P if max(q)>=1}
    inc.add(single(2,b)+2*flag(b,b))
    for p in roots:
        a=touched(p)
        inc.add(single(2,a)+flag(a,a)+flag(b,a))
    # If L>=2 lines pass through the new point, Pnew+sum(C_i) is a
    # nonnegative combination of C_i and Pnew+2*C_i.
    rays=list(dict.fromkeys([g0]+[gamma(v) for c in inc for v in (c,newpt+2*c)]))
    S=sep(rays)
    print("b",b,"clique",clique,"distinct rays",len(rays),
          "base mu",g0[0],"common gaps",len(S)-1,
          "first/last",([str(S[1]),str(S[-1])] if len(S)>1 else []),flush=True)
    if len(S)!=37:
        print("individual changes",[len(sep([g]))-1 for g in rays],flush=True)
    if b==4 and clique:
        print("K75 universal local-extension sign witnesses:",[str(x) for x in S],flush=True)
    return g0

start=monotonic()
for b in (4,1,2,3):
    for clique in (True,False):
        test(b,clique)
print("seconds",round(monotonic()-start,1))
```
