```python
import ctypes as C, ctypes.util as U
from itertools import combinations, combinations_with_replacement
from functools import reduce, lru_cache
from collections import Counter
from math import gcd, comb
import sympy as sp

P, I = C.c_void_p, C.c_int
lib = C.CDLL(U.find_library("isl"))
def bind(name, result, *args):
    f = getattr(lib, "isl_"+name)
    f.restype, f.argtypes = result, list(args)
    return f
ctx = bind("ctx_alloc", P)()
read = bind("basic_set_read_from_str", P, P, C.c_char_p)
red = bind("basic_set_remove_redundancies", P, P)
detect = bind("basic_set_detect_equalities", P, P)
eqmat = bind("basic_set_equalities_matrix", P, P, I,I,I,I,I)
ineqmat = bind("basic_set_inequalities_matrix", P, P, I,I,I,I,I)
rows = bind("mat_rows", I, P)
cols = bind("mat_cols", I, P)
val = bind("mat_get_element_val", P, P,I,I)
num = bind("val_get_num_si", C.c_long, P)
vfree = bind("val_free", P,P)
mfree = bind("mat_free", P,P)
bfree = bind("basic_set_free", P,P)

def readmat(m):
    out=[]
    for i in range(rows(m)):
        rr=[]
        for j in range(cols(m)):
            v=val(m,i,j); rr.append(num(v)); vfree(v)
        assert rr[0]==0
        out.append(rr[1:])
    mfree(m)
    return out

n=6
N=25
eye=sp.eye(N)
zero=sp.zeros(1,N)
def sm(seq):
    return sum(seq,zero)
L=[eye[i,:] for i in range(5)]
t={}
u=5
for i in range(6):
    for j in range(i+1):
        if (i,j)!=(5,5):
            t[i,j]=eye[u,:]; u+=1
def v(i,j): return t.get((i,j),zero)
l=[sm(L[i:]) for i in range(6)]
m=[sm(v(i,j) for i in range(6)) for j in range(6)]
p=[l[i]+sm(v(i,j) for j in range(6)) for i in range(6)]
# Boundary spectra are lambda, mu, dual(nu), expressed in their gaps.
gaps=[L,[m[i]-m[i+1] for i in range(5)],[p[i]-p[i+1] for i in reversed(range(5))]]
ineq=L+list(t.values())
for i in range(1,6):
    for j in range(i+1):
        ineq.append(L[i-1]+sm(v(i-1,a) for a in range(j))-sm(v(i,a) for a in range(j+1)))
    for j in range(1,i+1):
        ineq.append(sm(v(a,j-1) for a in range(i))-sm(v(a,j) for a in range(i+1)))

def expr(r):
    return '('+(' + '.join('%d*x%d'%(a,i) for i,a in enumerate(r) if a) or '0')+')'
base=[expr(r)+'>=0' for r in ineq]
names=','.join('x%d'%i for i in range(N))
def eg(a,b):
    if b==0: return abs(a), (1 if a>=0 else -1), 0
    d,v,w=eg(b,a%b)
    return d,w,v-(a//b)*w
def lattice_kernel(E):
    B=sp.eye(N)
    for r in E:
        a=list(sp.Matrix([r])*B)
        if not any(a): continue
        j=next(j for j,v in enumerate(a) if v)
        B.col_swap(0,j); a[0],a[j]=a[j],a[0]
        for j in range(1,len(a)):
            if not a[j]: continue
            s,t=a[0],a[j]
            d,u,w=eg(s,t)
            b,c=B[:,0],B[:,j]
            B[:,0],B[:,j]=u*b+w*c,(-t//d)*b+(s//d)*c
            a[0],a[j]=d,0
        B=B[:,1:]
    return B

@lru_cache(None)
def LR(la,mu,nu):
    @lru_cache(None)
    def row(i,used,prev):
        if i==6: return int(used==mu)
        width=nu[i]-la[i]
        gap=la[i-1]-la[i] if i else width
        cnt=[0]*6
        def letters(j,left,upper):
            if j>i:
                if left: return 0
                return row(i+1,tuple(u+v for u,v in zip(used,cnt)),tuple(cnt))
            hi=min(left,mu[j]-used[j],upper-(width-left))
            if j: hi=min(hi,used[j-1]-used[j])
            ans=0
            for cnt[j] in range(left if j==i else 0,hi+1):
                ans+=letters(j+1,left-cnt[j],upper+prev[j])
            cnt[j]=0
            return ans
        return letters(0,width,gap)
    return row(0,(0,)*6,(0,)*6)

def face(T):
    cs=base+[expr(r)+'=0' for S,gr in zip(T,gaps) for h,r in enumerate(gr,1) if h not in S]
    b=read(ctx,('{ rat: ['+names+'] : '+' and '.join(cs)+' }').encode())
    assert b
    b=red(detect(b)); assert b
    E=readmat(eqmat(b,0,1,2,3,4))
    A=readmat(ineqmat(b,0,1,2,3,4)); bfree(b)
    B=lattice_kernel(E)
    G=sp.Matrix.vstack(*(r for gr in gaps for r in gr))*B
    d=B.cols-G.rank()
    if d!=2:
        return ('other_dimension',d,G.rank())
    normals=set()
    for r in A:
        s=tuple(map(int,sp.Matrix([r])*B))
        z=reduce(gcd,s,0)
        if z: normals.add(tuple(a//z for a in s))
    H=sp.Matrix(sorted(normals))
    # If all primitive relative facets have height one at an integral q,
    # relint(K) intersect lattice = q + (K intersect lattice), exactly.
    sol=sp.linsolve((H,sp.ones(H.rows,1)))
    if not sol: return ('inconsistent_unit_heights',B.cols,H.rows)
    y=next(iter(sol))
    if not all(a.is_Integer for a in y): return ('nonintegral_unit_heights',B.cols,H.rows)
    q=B*sp.Matrix(y)
    triple=tuple(tuple(int((r*q)[0]) for r in s) for s in (l,m,p))
    F=LR(*triple)
    return ('complete',F,triple,tuple(map(int,q)),H.rows,G.rank())

def cost(S):
    ends=(0,)+S+(6,)
    return sum(comb(b-a,2) for a,b in zip(ends,ends[1:]))
masks=[S for k in range(1,6) for S in combinations(range(1,6),k)]
stats=Counter(); samples={}; lower=None
for T in combinations_with_replacement(masks,3):
    if 10-sum(map(cost,T))!=2: continue
    dual=tuple(sorted((tuple(sorted(6-h for h in s)) for s in T),key=lambda s:(len(s),s)))
    if T>dual: continue
    orbit=1+(T!=dual)
    result=face(T)
    status=result[0]
    key=(sum(map(len,T)),status,result[1] if status in ('complete','other_dimension') else None)
    stats[key]+=orbit
    samples.setdefault((status,key[2]),(T,result))
    if status=='complete':
        if lower is None or result[1]<lower:
            lower=result[1]
            print("new minimum at unique minimal relative-interior hive:",T,result,flush=True)
        if result[1]==3:
            abc=result[2]
            print("CANDIDATE F(2)=",LR(*(tuple(2*i for i in a) for a in abc)),abc,flush=True)
    elif status!='other_dimension':
        print("not excluded",T,result,flush=True)
print("histogram (gap count, status, coefficient or actual dimension), up to permutations:",sorted(stats.items()))
for k,s in sorted(samples.items(),key=str):
    print("sample",k,s)
```
