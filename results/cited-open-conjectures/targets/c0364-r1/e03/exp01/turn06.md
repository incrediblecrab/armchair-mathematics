```python
import ctypes as C, ctypes.util as U, time
from itertools import combinations, combinations_with_replacement
from functools import lru_cache, reduce
from collections import Counter
from math import gcd, comb
import sympy as sp

P,I,S=C.c_void_p,C.c_int,C.c_char_p
lib=C.CDLL(U.find_library("isl"))
def bind(name,ret,*args):
    f=getattr(lib,"isl_"+name); f.restype=ret; f.argtypes=list(args); return f
ctx=bind("ctx_alloc",P)()
br=bind("basic_set_read_from_str",P,P,S)
detect=bind("basic_set_detect_equalities",P,P)
red=bind("basic_set_remove_redundancies",P,P)
eq=bind("basic_set_equalities_matrix",P,P,I,I,I,I,I)
iq=bind("basic_set_inequalities_matrix",P,P,I,I,I,I,I)
nr=bind("mat_rows",I,P); nc=bind("mat_cols",I,P)
ve=bind("mat_get_element_val",P,P,I,I); vn=bind("val_get_num_si",C.c_long,P)
vf=bind("val_free",P,P); mf=bind("mat_free",P,P); bf=bind("basic_set_free",P,P)
sample=bind("basic_set_sample_point",P,P); void=bind("point_is_void",I,P)
coord=bind("point_get_coordinate_val",P,P,I,I); pf=bind("point_free",P,P)
def iv(v):
    assert v
    x=vn(v); vf(v); return x
def matrix(m):
    assert m
    a=[tuple(iv(ve(m,i,j)) for j in range(1,nc(m))) for i in range(nr(m))]
    mf(m); return a
def expr(r):
    return '('+(' + '.join('%d*x%d'%(a,i) for i,a in enumerate(r) if a) or '0')+')'
def basic(k,cs,rat=False):
    txt='{ '+('rat: ' if rat else '')+'['+','.join('x%d'%i for i in range(k))+'] : '+' and '.join(cs)+' }'
    b=br(ctx,txt.encode()); assert b; return b
def ipoint(k,cs):
    p=sample(basic(k,cs)); assert p
    empty=void(p); assert empty in (0,1)
    x=None if empty else tuple(iv(coord(p,3,i)) for i in range(k))
    pf(p); return x
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def prim(r):
    g=reduce(gcd,r,0) or 1
    return tuple(a//g for a in r)
def rank(rr):
    piv={}
    for v in rr:
        for i in range(len(v)):
            if not v[i]: continue
            if i not in piv:
                piv[i]=v; break
            u=piv[i]; g=gcd(u[i],v[i]); s,t=u[i]//g,v[i]//g
            v=prim(tuple(s*a-t*b for a,b in zip(v,u)))
    return len(piv)

N=25; e=sp.eye(N); zero=sp.zeros(1,N)
def sm(seq): return sum(seq,zero)
L=[e[i,:] for i in range(5)]
indices=[(i,j) for i in range(6) for j in range(i+1) if (i,j)!=(5,5)]
cells={ij:e[a,:] for a,ij in enumerate(indices,5)}
def v(i,j): return cells.get((i,j),zero)
la=[sm(L[i:]) for i in range(6)]
mu=[sm(v(i,j) for i in range(6)) for j in range(6)]
nu=[la[i]+sm(v(i,j) for j in range(6)) for i in range(6)]
G=L+[mu[i]-mu[i+1] for i in range(5)]+[nu[i]-nu[i+1] for i in reversed(range(5))]
A=L+list(cells.values())
for i in range(1,6):
    for j in range(i+1):
        A.append(L[i-1]+sm(v(i-1,a) for a in range(j))-sm(v(i,a) for a in range(j+1)))
    for j in range(1,i+1):
        A.append(sm(v(a,j-1) for a in range(i))-sm(v(a,j) for a in range(i+1)))
base=[expr(r)+'>=0' for r in A]
walls=[expr(r)+'=0' for r in G]
boundary=[[tuple(map(int,r)) for r in z] for z in (la,mu,nu)]
kernel=[tuple(map(int,v*v.applyfunc(sp.denom).applyfunc(int).applyfunc(abs).applyfunc(int)[0])) for v in []]
kernel=[]
for v0 in sp.Matrix.vstack(*G).nullspace():
    q=sp.ilcm(*(a.q for a in v0))
    kernel.append(tuple(int(a*q) for a in v0))
assert len(kernel)==10
@lru_cache(None)
def on_kernel(r): return tuple(dot(r,y) for y in kernel)

@lru_cache(None)
def LR(l,m,n):
    if sum(l)+sum(m)!=sum(n) or any(x>y for x,y in zip(l,n)): return 0
    cells=[(i,j) for i in range(len(n)) for j in range(n[i]-1,l[i]-1,-1)]
    a=[0]*len(m); tab={}
    def rec(k):
        if k==len(cells): return 1
        i,j=cells[k]; s=0
        for t in range(tab.get((i-1,j),-1)+1,min(i,tab.get((i,j+1),len(m)-1))+1):
            if a[t]==m[t] or (t and a[t]==a[t-1]): continue
            a[t]+=1; tab[i,j]=t; s+=rec(k+1); del tab[i,j]; a[t]-=1
        return s
    return rec(0)

horn_zero=set()
horn=[]
for r in range(1,6):
    subs=list(combinations(range(6),r))
    def part(T): return tuple(j-i for i,j in reversed(list(enumerate(T))))
    for a in subs:
        for b in subs:
            for c in subs:
                if LR(part(a),part(b),part(c))!=1: continue
                row=[6*sum(j<h for j in z)-h*r for z in (a,b,tuple(5-j for j in c)) for h in range(1,6)]
                horn.append(sum(1<<j for j,t in enumerate(row) if t))
assert len(horn)==521
horn=set(horn)

def eg(a,b):
    if not b: return abs(a),1 if a>=0 else -1,0
    d,v,w=eg(b,a%b); return d,w,v-(a//b)*w
def lattice(E):
    basis=[tuple(int(i==j) for i in range(N)) for j in range(N)]
    for r in E:
        aa=[dot(r,b) for b in basis]
        if not any(aa): continue
        j=next(j for j,x in enumerate(aa) if x)
        aa[0],aa[j]=aa[j],aa[0]; basis[0],basis[j]=basis[j],basis[0]
        for j,t in enumerate(aa[1:],1):
            if not t: continue
            s=aa[0]; d,u,w=eg(s,t); b,c=basis[0],basis[j]
            basis[0]=tuple(u*x+w*y for x,y in zip(b,c))
            basis[j]=tuple((-t//d)*x+(s//d)*y for x,y in zip(b,c)); aa[0]=d
        basis=basis[1:]
    return basis
def generator(b,E):
    b=red(b); assert b
    H=list({prim(r) for r in matrix(iq(b,0,1,2,3,4))})
    bf(b)
    B=lattice(E)
    R={prim(tuple(dot(r,v) for v in B)) for r in H}
    assert (0,)*len(B) not in R and rank(R)==len(B)
    y=ipoint(len(B),[expr(r)+'=1' for r in R])
    if y is None: return None
    x=tuple(dot(y,r) for r in zip(*B))
    abc=tuple(tuple(dot(x,r) for r in z) for z in boundary)
    return LR(*abc),abc,x

def cost(s):
    ends=(0,)+s+(6,)
    return sum(comb(b-a,2) for a,b in zip(ends,ends[1:]))
masks=[s for k in range(1,6) for s in combinations(range(1,6),k)]
todo=[]
for T in combinations_with_replacement(masks,3):
    dual=tuple(sorted((tuple(sorted(6-h for h in s)) for s in T),key=lambda s:(len(s),s)))
    if T<=dual:
        todo.append((T,1+(T!=dual)))
full=Counter(); dim2=Counter(); minima={}; misses=[]; start=time.monotonic()
for ti,(T,mult) in enumerate(todo):
    k=sum(map(len,T)); nominal=10-sum(map(cost,T))
    active=sum(1<<(5*a+h-1) for a,z in enumerate(T) for h in z)
    b=detect(basic(N,base+[w for j,w in enumerate(walls) if not active>>j&1],True))
    assert b
    E=matrix(eq(b,0,1,2,3,4))
    d=10-rank(on_kernel(r) for r in E)
    g=N-len(E)-d
    strict=(g==k and all(active&h for h in horn))
    full[d,strict]+=mult
    if d!=2:
        bf(b); continue
    ans=generator(b,E)
    if ans is None:
        misses.append(T); dim2[strict,nominal,'unfinished']+=mult; continue
    f,abc,x=ans
    dim2[strict,nominal,f]+=mult
    if strict not in minima or f<minima[strict][0]:
        minima[strict]=(f,T,abc,x)
    if f<=3:
        print("CHECK",f,T,abc,x,"F(2)",LR(*(tuple(2*i for i in a) for a in abc)),flush=True)
print("wall patterns processed",len(todo),"with dual multiplicity",sum(m for t,m in todo))
print("actual generic dimension and strict-Horn status",sorted(full.items()))
print("dimension two: (strict Horn, nominal dimension, minimum interior-witness coefficient):",
      sorted(dim2.items(),key=str))
print("unresolved dimension-two representatives",misses)
print("attained minima",minima,"seconds",round(time.monotonic()-start,2))
```
