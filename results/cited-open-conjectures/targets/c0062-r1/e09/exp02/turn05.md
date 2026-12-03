```python
from collections import Counter
from functools import cache
from itertools import product, accumulate
from math import comb
import numpy as np

@cache
def strips(O, n):
    return [tuple(x for x in I if x) for I in product(
        *(range(b, a+1) for a,b in zip(O, O[1:]+(0,))))
        if sum(O)-sum(I)==n]

@cache
def edge(O, I):
    O,I=O+(0,)*(6-len(O)),I+(0,)*(6-len(I))
    f=Counter()
    for j in range(5):
        H,h=sum(a>j for a in O),sum(a>j for a in I)
        C=sum(a>j for a in (5,3,1))
        if H!=h:
            for b,w in enumerate((5,3,1)):
                if w>j:
                    f[w-j-1,H-2*b,C-b]+=1
                    f[w-j-1,H-2*b,C-b-1]-=1
        for R,H0,sgn in ((O,H,1),(I,h,-1)):
            for i,r in enumerate(R):
                if r>j:
                    sw=int(O[i]!=I[i] and H==h)
                    f[r-j-1+sw,H0-i-sw,C-1-i//2]+=sgn
    return {h:e for h,e in f.items() if e}

def mul(p,h):
    r=Counter(p)
    for (i,j,l),v in p.items():
        r[i+h[0],j+h[1],l+h[2]]-=v
    return {u:v for u,v in r.items() if v}

def divexact(p,h):
    rem=p.copy()
    res={}
    bounds=tuple(map(max,zip(*p)))
    for u in sorted(p):
        a,b,c=u
        v=rem.pop(u,0)
        while v:
            assert a<=bounds[0] and b<=bounds[1] and c<=bounds[2]
            res[a,b,c]=v
            a,b,c=a+h[0],b+h[1],c+h[2]
            v+=rem.pop((a,b,c),0)
    assert not rem
    return res

def family():
    O=(5,5,3,3,1,1)
    paths=[]
    for a,b,w in ((4,3,(1,0)),(4,4,(-1,0)),(5,4,(1,1)),
                  (5,2,(-1,1)),(5,3,(0,-1)),(5,5,(0,-1))):
        for I in strips(O,a):
            for J in strips(I,b):
                ex=Counter(edge(O,I))
                ex.update(edge(I,J))
                paths.append((sum(comb(r,2) for r in J)-10,w,ex))
    keys=sorted(set().union(*(ex.keys() for _,_,ex in paths)))
    common={h:min(ex[h] for _,_,ex in paths) for h in keys}
    total=Counter()
    for shift,(w0,w1),ex in paths:
        p={(0,0,0):1}
        for h in keys:
            for _ in range(ex[h]-common[h]):
                p=mul(p,h)
        for (i,j,l),v in p.items():
            total[i+shift,j,l]+=w0*v
            total[i+shift,j+1,l]+=w1*v
    p={u:v for u,v in total.items() if v}
    for h,e in common.items():
        for _ in range(e):
            p=mul(p,h)
    for h,e in common.items():
        for _ in range(-e):
            p=divexact(p,h)
    return p

F=family()
assert len(F)==302 and tuple(map(max,zip(*F)))==(16,32,18)
assert all(sum(v*i**a*j**b*l**c for (i,j,l),v in F.items())==0
           for a,b,c in product(range(7),repeat=3) if a+b+c<7)
fac=[1]
for r in range(2,12):
    fac=[sum(fac[max(0,j-r+1):j+1]) for j in range(len(fac)+r-1)]
N=Counter()
for (i,j,l),v in F.items():
    for z,b in enumerate(fac,j):
        N[i,z,l]+=v*b
N={u:v for u,v in N.items() if v}

@cache
def simplex(dim):
    return tuple(u for u in product(range(7),repeat=dim) if sum(u)<=6)

def certify_grid(dim,func,stats,bad,label):
    # Every active binomial is a polynomial of total degree <=6.
    pts=simplex(dim)
    grid={u:func(*u) for u in pts}
    for axis in range(dim):
        for u in pts:
            if u[axis]:
                continue
            line=[u[:axis]+(a,)+u[axis+1:] for a in range(7-sum(u))]
            vals=[grid[v] for v in line]
            for v in line:
                grid[v]=vals[0]
                vals=[b-a for a,b in zip(vals,vals[1:])]
    stats["chambers"]+=grid[(0,)*dim].size
    for u,arr in grid.items():
        nn=int(np.count_nonzero(arr<0))
        stats["newton_entries"]+=arr.size
        stats["negative"]+=nn
        if nn and len(bad)<4:
            where=tuple(map(int,np.argwhere(arr<0)[0]))
            bad.append((label,u,where,int(arr[where])))

def sector(reverse):
    # D is the major parameter, y the minor one; exponent = iD + l*y + j.
    terms=[(l,j,i,v) if reverse else (i,j,l,v) for (i,j,l),v in N.items()]
    M,L,U=(max(t[a] for t in terms) for a in range(3))
    def samples(y,wmax):
        T=U*y+L
        rows=[[0]*(T+1) for _ in range(M+1)]
        for i,j,l,v in terms:
            rows[i][l*y+j]+=v
        out=[]
        for w in range(wmax+1):
            D=T+1+w
            p=[]
            for row in rows:
                p.extend(row)
                p.extend([0]*w)
            for _ in range(7):
                p=list(accumulate(p))
                assert p[-1]==0
            assert not any(p[-7:])
            out.append(np.asarray(p,dtype=object).reshape(M+1,D))
        return out

    # For D > U*y+L write degree = hD+r, 0<=r<D. All i<h
    # are active, all i>h inactive. Only the i=h threshold needs splitting.
    name="s-2 major" if reverse else "k major"
    big=Counter()
    bad=[]
    S=L+1
    near={S+a:samples(S+a,6-a) for a in range(7)}
    ls=np.arange(U+1,dtype=int)
    es=np.arange(L,dtype=int)
    def fixed_e(a,b):
        y=S+a
        return near[y][b][:,ls[:,None]*y+es]
    certify_grid(2,fixed_e,big,bad,"r=l*y+fixed e<L")
    def middle(a,b,c):
        e=L+c
        y=e+1+a
        return near[y][b][:,ls[:-1]*y+e]
    certify_grid(3,middle,big,bad,"r=l*y+e, L<=e<y")
    def end(a,b,c):
        y=S+a
        return near[y][b+c][:,U*y+L+c]
    certify_grid(3,end,big,bad,"r>=U*y+L")
    del near
    print(name,"y >=",S,"D >=",f"{U}*y+{L+1}",dict(big),bad,flush=True)

    small=Counter()
    bad=[]
    for y in range(L+1):
        T=U*y+L
        near=samples(y,6)
        certify_grid(1,lambda b:near[b][:,:T],small,bad,("fixed r<T",y))
        certify_grid(2,lambda b,c:near[b+c][:,T+c],small,bad,("r>=T",y))
    print(name,"0 <= y <=",L,"D >=",f"{U}*y+{L+1}",dict(small),bad,flush=True)

sector(False)
sector(True)
```
