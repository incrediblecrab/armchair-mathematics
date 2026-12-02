```python
from itertools import combinations, permutations, product
from functools import lru_cache, reduce
from collections import Counter
from math import gcd
import ctypes as C, ctypes.util as U
import sympy as sp

@lru_cache(None)
def LR(lam, mu, nu):
    n = len(lam)
    if sum(lam) + sum(mu) != sum(nu) or any(a > b for a,b in zip(lam,nu)):
        return 0
    @lru_cache(None)
    def row(i, used, prev):
        if i == n:
            return int(used == mu)
        width = nu[i] - lam[i]
        gap = lam[i-1] - lam[i] if i else width
        cnt = [0]*n
        def letters(j, left, upper):
            if j > i:
                return 0 if left else row(i+1,tuple(a+b for a,b in zip(used,cnt)),tuple(cnt))
            hi = min(left,mu[j]-used[j],upper-(width-left))
            if j:
                hi = min(hi,used[j-1]-used[j])
            lo = left if j == i else 0
            if i == n-1:
                lo = max(lo,mu[j]-used[j])
            ans = 0
            for cnt[j] in range(lo,hi+1):
                ans += letters(j+1,left-cnt[j],upper+prev[j])
            cnt[j] = 0
            return ans
        return letters(0,width,gap)
    return row(0,(0,)*n,(0,)*n)

def rebuild(x):
    a,b,c = [tuple(sum(x[5*j+i:5*j+5]) for i in range(6)) for j in range(3)]
    t,r = divmod(sum(a+b+c),6)
    assert not r
    return a,b,tuple(t-z for z in reversed(c))

codes = ('00000/00001/10000 00000/00010/01000 00000/00100/00100 '
         '00001/00001/01000 00001/00010/00100 00010/00010/00010 '
         '00010/00010/10100 00010/00100/10010 00010/01000/10001 '
         '00100/00100/01010 00100/00100/10001 00010/00101/01010 '
         '00010/01001/01001 00100/00101/01001 00100/01010/10101 '
         '00101/00101/00101 00200/01010/01010 01002/01010/01010').split()
B = set()
for code in codes:
    a = code.split('/')
    for v in (a,[s[::-1] for s in a]):
        for p in permutations(v):
            B.add(tuple(map(int,''.join(p))))
assert len(B)==112
H = [tuple(int(i==j) for j in range(15)) for i in range(15)]
for r in range(1,6):
    ss = list(combinations(range(6),r))
    ps = {s:tuple(a-i for i,a in reversed(list(enumerate(s)))) for s in ss}
    for a,b,c in product(ss,repeat=3):
        if LR(ps[a],ps[b],ps[c])==1:
            H.append(tuple(6*sum(i<h for i in s)-h*r
                           for s in (a,b,tuple(5-i for i in c)) for h in range(1,6)))
assert len(H)==536
def dot(x,r): return sum(a*b for a,b in zip(x,r))
def plus(x,y): return tuple(a+b for a,b in zip(x,y))

def boundary_generators(T):
    ix = {5*j+h-1 for j,s in enumerate(T) for h in s}
    atoms = sorted(x for x in B if all(i in ix or not a for i,a in enumerate(x)))
    supp = {}
    for j,r in enumerate(H):
        w = tuple(dot(x,r) for x in atoms)
        assert min(w)>=0
        s = frozenset(i for i,v in enumerate(w) if v)
        if not s:
            assert j<15 and j not in ix
        else:
            g = reduce(gcd,w,0)
            supp[s] = tuple(v//g for v in w)
    facets = [r for s,r in supp.items() if not any(z<s for z in supp)]
    ah = list(zip(*facets))
    gen = {(0,)*15:(0,)*len(facets)}
    used = [0]*len(facets)
    while not all(used):
        f = min((i for i in range(len(facets)) if not used[i]),key=lambda j:
                sum(v[j]==0 for v in gen.values())*sum(u[j]>0 for u in ah))
        used[f] = 1
        new = {x:v for x,v in gen.items() if v[f]}
        for x,v in gen.items():
            if v[f]: continue
            for b,u in zip(atoms,ah):
                if not u[f]: continue
                z,w = plus(x,b),plus(v,u)
                if z in new: continue
                if any(all(wi-bi>=ei for wi,bi,ei in zip(w,q,used)) for q in ah):
                    continue
                new[z]=w
        gen=new
    return sorted(gen),len(facets)

# Independent fixed-fiber certificate: take the exact rational affine hull
# first, then enumerate its vertices. Do not infer the dimension from tableaux.
lib = C.CDLL(U.find_library("isl")); P,I=C.c_void_p,C.c_int
def bind(name,ret,*args):
    f=getattr(lib,"isl_"+name); f.restype=ret; f.argtypes=list(args); return f
ctx=bind("ctx_alloc",P)()
read=bind("basic_set_read_from_str",P,P,C.c_char_p); detect=bind("basic_set_detect_equalities",P,P)
red=bind("basic_set_remove_redundancies",P,P)
em=bind("basic_set_equalities_matrix",P,P,I,I,I,I,I); im=bind("basic_set_inequalities_matrix",P,P,I,I,I,I,I)
nr=bind("mat_rows",I,P); nc=bind("mat_cols",I,P)
ve=bind("mat_get_element_val",P,P,I,I); vn=bind("val_get_num_si",C.c_long,P)
vf=bind("val_free",P,P); mf=bind("mat_free",P,P); bf=bind("basic_set_free",P,P)
def matrix(m):
    assert m
    a=[]
    for i in range(nr(m)):
        rr=[]
        for j in range(nc(m)):
            v=ve(m,i,j); rr.append(vn(v)); vf(v)
        a.append(rr)
    mf(m); return sp.Matrix(a)
def fiber(abc):
    la,mu,nu=abc
    ij=[(i,j) for i in range(6) for j in range(i+1) if mu[j] and nu[i]>la[i]]
    k=len(ij); eye=sp.eye(k+1); zero=sp.zeros(1,k+1); one=eye[0,:]
    cells={a:eye[t,:] for t,a in enumerate(ij,1)}
    def sm(ss): return sum(ss,zero)
    def v(i,j): return cells.get((i,j),zero)
    eqs=[sm(v(i,j) for j in range(6))-(nu[i]-la[i])*one for i in range(6)]
    eqs += [sm(v(i,j) for i in range(6))-mu[j]*one for j in range(6)]
    ineq=list(cells.values())
    for i in range(1,6):
        for j in range(i+1):
            ineq.append((la[i-1]-la[i])*one+sm(v(i-1,t) for t in range(j))-sm(v(i,t) for t in range(j+1)))
        for j in range(1,i+1):
            ineq.append(sm(v(t,j-1) for t in range(i))-sm(v(t,j) for t in range(i+1)))
    def form(r):
        return '('+str(r[0])+''.join(' + %d*x%d'%(a,i) for i,a in enumerate(list(r)[1:]) if a)+')'
    cs=[form(r)+'=0' for r in eqs]+[form(r)+'>=0' for r in ineq]
    text='{ rat: ['+','.join('x%d'%i for i in range(k))+'] : '+' and '.join(cs)+' }'
    b=red(detect(read(ctx,text.encode()))); assert b
    E=matrix(em(b,0,1,2,3,4)); A=matrix(im(b,0,1,2,3,4)); bf(b)
    R,piv=E[:,1:].row_join(-E[:,0]).rref()
    free=[j for j in range(k) if j not in piv]; d=len(free)
    D=sp.zeros(k+1,d+1); D[0,0]=1
    for i,j in enumerate(free): D[j+1,i+1]=1
    for i,j in enumerate(piv):
        D[j+1,0]=R[i,-1]
        for t,h in enumerate(free): D[j+1,t+1]=-R[i,h]
    assert E*D==sp.zeros(E.rows,d+1)
    A=A*D
    vertices=set()
    for ix in combinations(range(A.rows),d):
        Y=A[list(ix),1:]
        if not Y.det(): continue
        x=Y.inv()*(-A[list(ix),0])
        if min(A*sp.Matrix([1,*x]))>=0: vertices.add(tuple(x))
    F=[]; interior=[]
    for M in range(1,d+1):
        bounds=[range(int(sp.ceiling(M*min(x[i] for x in vertices))),
                      int(sp.floor(M*max(x[i] for x in vertices)))+1) for i in range(d)]
        count=inside=0
        for x in product(*bounds):
            y=sp.Matrix([M,*x]); sl=A*y
            if min(sl)>=0 and all(a.is_Integer for a in D*y):
                count+=1; inside+=min(sl)>0
        assert count==LR(*(tuple(M*j for j in a) for a in abc))
        F.append(count); interior.append(inside)
    t=sp.symbols('M')
    polynomial=sp.factor(sp.interpolate(list(enumerate([1]+F)),t))
    return dict(d=d,free=[(ij[j][0]+1,ij[j][1]+1) for j in free],
                integral_param=all(a.is_Integer for a in D),facets=A.tolist(),
                vertices=sorted(vertices),F=F,I=interior,poly=str(polynomial))

T2=((2,),(1,2,3,4),(1,2,3,4,5))
T3=((2,4),(1,2,4),(2,4,5))
for T in (T2,T3):
    X,nf=boundary_generators(T)
    freq=Counter(LR(*rebuild(x)) for x in X)
    print("boundary face",T,"facets",nf,"complete generators",len(X),"LR histogram",sorted(freq.items()))
    f=min(freq); x=next(x for x in X if LR(*rebuild(x))==f)
    abc=rebuild(x)
    print("sharp boundary generator",abc,fiber(abc),flush=True)
q=((6,6,0,0,0,0),(9,7,5,3,0,0),(11,9,7,5,3,1))
print("same d=2 face, minimal relative-interior hive boundary",q,fiber(q),flush=True)
```
