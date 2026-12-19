```python
from pathlib import Path
from tempfile import mkstemp
import os

old = Path("/home/runner/work/_temp/w/lr_chambers_7xsgcook.py")
fd, module = mkstemp(prefix="lr_content_fan_", suffix=".py", dir=".")
os.close(fd)
source = "exec(compile(open(%r).read(),%r,'exec'))\n" % (str(old),str(old)) + r'''
from collections import deque
from itertools import chain

def cross3(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def dot3(a,b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]

def hull3(pts):
    pts=sorted(set(pts),key=lambda v:(Q(v[1],v[0]),Q(v[2],v[0])))
    def half(it):
        st=[]
        for v in it:
            while len(st)>=2 and dot3(cross3(st[-2],st[-1]),v)<=0:
                st.pop()
            st.append(v)
        return st[:-1]
    return tuple(half(pts)+half(reversed(pts)))

def cyc(a):
    return zip(a,a[1:]+a[:1])

def content_cells(P):
    image=[primitive((v[0],weight(v,3,0),weight(v,3,1))) for v,_ in P]
    masks=[a for _,a in P]
    inc={}
    for i,a in enumerate(masks):
        while a:
            f=a&-a
            inc[f]=inc.get(f,0)|(1<<i)
            a^=f
    allv=(1<<len(P))-1
    lines=set()
    for i,ai in enumerate(masks):
        for j in range(i):
            if image[i]==image[j]:
                continue
            common=ai & masks[j]
            s=allv
            while common and s.bit_count()>2:
                f=common&-common
                s &= inc[f]
                common ^= f
            if s.bit_count()!=2:
                continue
            line=primitive(cross3(image[i],image[j]))
            lines.add(max(line,tuple(-x for x in line)))
    cells=[hull3(image)]
    assert len(cells[0])>=3
    for line in sorted(lines):
        nxt=[]
        for poly in cells:
            vals=[dot3(line,v) for v in poly]
            if min(vals)>=0 or max(vals)<=0:
                nxt.append(poly)
                continue
            sides=([],[])
            for (u,v),(s,t) in zip(cyc(poly),cyc(vals)):
                if s>=0: sides[0].append(u)
                if s<=0: sides[1].append(u)
                if s*t<0:
                    w=primitive(tuple(abs(t)*a+abs(s)*b for a,b in zip(u,v)))
                    sides[0].append(w)
                    sides[1].append(w)
            nxt.extend(map(tuple,sides))
        cells=nxt
        if len(cells)>16000:
            raise OverflowError(("cell budget",len(cells)))
    return cells,len(lines)

@lru_cache(maxsize=24000)
def simplex_gens(a,b,c):
    # Enumerate Z^3 / [a b c] Z^3 via inverse-matrix numerators modulo det.
    A=(cross3(b,c),cross3(c,a),cross3(a,b))
    D=dot3(A[0],a)
    assert D>0
    if D==1: return (a,b,c)
    if D>18000: raise OverflowError(("parallelepiped determinant",D))
    moves=tuple(zip(*A))
    z=(0,0,0)
    todo,seen=deque([z]),{z}
    out=[a,b,c]
    while todo:
        t=todo.popleft()
        if t!=z:
            w=tuple(t[0]*x+t[1]*y+t[2]*u for x,y,u in zip(a,b,c))
            assert all(x%D==0 for x in w)
            out.append(tuple(x//D for x in w))
        for m in moves:
            s=tuple((x+y)%D for x,y in zip(t,m))
            if s not in seen:
                seen.add(s)
                todo.append(s)
    assert len(seen)==D
    return tuple(out)

def hb3(poly):
    planes=[cross3(a,b) for a,b in cyc(poly)]
    # Rotate to smallest denominator before triangulating.
    k=poly.index(min(poly))
    poly=poly[k:]+poly[:k]
    cand=set(chain.from_iterable(simplex_gens(poly[0],a,b)
               for a,b in zip(poly[1:-1],poly[2:])))
    basis=[]
    slacks=[]
    for v in sorted(cand):
        s=[dot3(l,v) for l in planes]
        assert min(s)>=0
        if not any(all(x>=y for x,y in zip(s,t)) for t in slacks):
            basis.append(v)
            slacks.append(s)
    return tuple(basis)

def fullfan(rows,overlaps):
    k=3
    lam,nu=shape(rows,overlaps)
    assert reduce(gcd,lam+nu)==1
    P=all_content_poly(rows,overlaps)
    cells,nlines=content_cells(P)
    bases=[hb3(c) for c in cells]
    gens=sorted(set(chain.from_iterable(bases)))
    print("SHAPE",rows,overlaps,"vertices/edge-lines/closed cones/generators",
          (len(P),nlines,len(cells),len(gens)),
          "largest scale",max(p for p,_,_ in gens),flush=True)
    bygen={}
    S1={}
    hist=Counter()
    witness=None
    for g in gens:
        p,x,y=g
        mu=(x,y,p*sum(rows)-x-y)
        z=Q(x,p)
        if z not in S1:
            S1[z]=section(P,3,0,z)
        T=section(S1[z],3,1,Q(y,p))
        assert T
        frac=any(p%v[0] for v,_ in T)
        tabs=tableaux(rows,overlaps,mu,p,4)
        n=len(tabs)
        assert n
        typ=None
        if n==3:
            d,I,f=classify(T,p,tabs)
            assert f==frac
            typ=(d,I)
            if d not in (1,2) or (d==2 and I):
                for M in range(2,max(4,2*d+2)):
                    F=len(tableaux(rows,overlaps,tuple(M*a for a in mu),M*p))
                    if F not in (2*M+1,(M+1)*(M+2)//2):
                        print("COUNTEREXAMPLE",tuple(p*a for a in lam),mu,
                              tuple(p*a for a in nu),"unit tableaux",tabs,
                              "dimension/interior",typ,"M,F",M,F,flush=True)
                        return
                raise AssertionError(("exceptional geometry",g,typ))
        bygen[g]=(frac,n,typ)
        hist[(frac,n,typ)]+=1
        if frac and witness is None:
            v=next(v for v,_ in T if p%v[0])
            witness=(g,mu,len(tableaux(rows,overlaps,mu,p,40)),v)
    mixed=[]
    fraccones=0
    for i,H in enumerate(bases):
        if any(bygen[g][0] for g in H):
            fraccones+=1
            if any(bygen[g][1]==3 for g in H):
                mixed.append(i)
    print("generator histogram (fractional,count capped at 4,(d,I))",dict(hist),
          "fractional cones",fraccones,"also with a base-three generator",len(mixed),
          "fractional witness (g,mu,count capped at 40,homogeneous vertex)",witness,
          flush=True)
    if mixed:
        i=mixed[0]
        print("mixed cone rays",cells[i],"Hilbert basis with generator types",
              [(g,bygen[g]) for g in bases[i]],flush=True)
'''
Path(module).write_text(source)
print("module",module,flush=True)
exec(compile(source,module,"exec"))
for rows,overlaps in [
    ((2,2,3,1,1,1),(1,0,0,0,0)),
    ((2,2,3,1,1,1,1),(1,0,0,0,0,1)),
    ((4,3,4,3,3,2,2),(2,1,2,2,1,2)),
]:
    try:
        fullfan(rows,overlaps)
    except OverflowError as e:
        print("budget",e,flush=True)
```
