```python
from itertools import product
from collections import Counter
from functools import lru_cache
from fractions import Fraction
import ctypes as C, ctypes.util, hashlib

# Independent unbounded domain-coverage audit. Rather than extrapolating
# from depth samples, subtract the tested boxes and provably positive
# regions from the entire four-variable integer dominance cone.
I=(1,0,0,1); A=(-1,0,3,1); B=(1,1,0,-1); O=(1,0,-3,-1)
def mv(H,u):
    a,b,c,d=H; x,y=u
    return a*x+b*y,c*x+d*y
def mm(H,K):
    a,b,c,d=H; e,f,g,h=K
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
F=[I]
for H in F:
    for G in (A,B):
        K=mm(H,G)
        if K not in F: F.append(K)
fi={H:i for i,H in enumerate(F)}
mt=[[fi[mm(H,K)] for K in F] for H in F]
gen=((0,1,fi[O]),(0,0,fi[A]),(0,0,fi[B]))
def step(u,s):
    x,y,h=u; c,d,j=gen[s]; c,d=mv(F[h],(c,d))
    return x+c,y+d,mt[h][j]
ff=[tuple(int(z<0) for z in mv(H,(1,1))) for H in F]
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
def length(u):
    x,y,h=u; c,d=mv(F[h],(1,1))
    return sum(abs(i*x+j*y+(i*c+j*d)//12) for i,j in roots)
def dual(n,H):
    a,b=n; i,j,k,l=H
    return a*i+b*k,a*j+b*l
ns=sorted({dual(n,H) for n in ((2,1),(3,2)) for H in F})
D=[tuple(max(dual(n,H)[i] for H in F) for i in (0,1)) for n in ns]
@lru_cache(None)
def supp(w):
    if w==(0,0,0): return ((0,)*12,)+(None,)*11
    s=next(s for s in range(3) if length(step(w,s))<length(w))
    old=supp(step(w,s)); G=gen[s]; out=[]
    for h in range(12):
        k=mt[h][G[2]]; X,Y=mv(F[k],G[:2]); u,v=old[h],old[k]
        if v is not None: v=tuple(t+i*X+j*Y for (i,j),t in zip(ns,v))
        out.append(v if u is None else u if v is None else tuple(map(max,u,v)))
    return tuple(out)
loss={}; absent=set()
for i,j in product(range(3),repeat=2):
    losses=[]
    for p,h in product(range(12),repeat=2):
        a,b=i+ff[h][0],j+ff[h][1]
        w=(*mv(F[p],(a,b)),mt[p][h])
        for t in supp(w):
            if t is None: absent.add((i,j))
            else: losses.extend(A*a+B*b-m for (A,B),m in zip(D,t))
    assert min(losses)>=0
    loss[i,j]=max(losses)
assert absent=={(0,0)}
assert all((a>=n and b>=m) for (a,b),(n,m) in zip(D,ns))
assert all(next(i for i,n in enumerate(ns) if n==ab)>=0 for ab in set(D))
print("all-residue inner-polygon losses:",loss)

# At the smaller top k=0 on the recentered line must be feasible in all
# six directions. The guaranteed number of new integer endpoints, minus
# the increase in top length, is strictly positive.
vs=((2,-3),(1,-2),(1,-1),(1,-3),(1,0),(0,1))
def gain(da,db):
    total=0
    for x,y in vs:
        for sign in (-1,1):
            q=min(Fraction(A*da+B*db,sign*(i*x+j*y))
                  for (A,B),(i,j) in zip(D,ns) if sign*(i*x+j*y)>0)
            total+=q.numerator//q.denominator
    return total-10*da-6*db
shr=[(1,0),(0,2),(2,0)]
print("guaranteed defect gains:",[(s,gain(*s)) for s in shr])
assert all(gain(*s)>0 for s in shr)

lib=C.CDLL(ctypes.util.find_library("isl")); ptr=C.c_void_p
def fn(n,ret,*args):
    f=getattr(lib,"isl_"+n);f.restype=ret;f.argtypes=args;return f
ctx=fn("ctx_alloc",ptr)()
rd=fn("set_read_from_str",ptr,ptr,C.c_char_p)
sub=fn("set_subtract",ptr,ptr,ptr)
empty=fn("set_is_empty",C.c_int,ptr)
free=fn("set_free",ptr,ptr)
digest=hashlib.sha256()
def read(condition):
    text="{ [a,b,c,d] : "+condition+" }"
    digest.update((text+"\n").encode())
    P=rd(ctx,text.encode());assert P,text
    return P
def disj(strings): return "("+" or ".join("("+s+")" for s in strings)+")"
boxes=[]
for i in range(4):
    for j in range(7 if i==0 else 5):
        boxes.append(f"a=c+{i} and b=d+{j}")
for t in range(7):
    boxes.append(f"c>=a and b=d+2c-2a+{t}")
for r in range(3):
    for i in range((2*r+2)//3,4):
        boxes.append(f"exists (k : k>=0 and d=b+3k+{r} and a=c+2k+{i})")
assert len(boxes)==38
M="(2a+b-2c-d)"; N="(3a+2b-3c-2d)"
for f,g in sorted(set(ff)):
    C0=read(f"a>={f} and b>={g} and c>=0 and d>=0 and {M}>=0 and {N}>=0")
    C0=sub(C0,read(disj(boxes))); assert C0
    cuts=[]
    for da,db in shr:
        for i,j in product(range(3),repeat=2):
            if (i,j) in absent or (da and i!=2) or (db and j!=2): continue
            c1=(">=" if i==2 else "=");c2=(">=" if j==2 else "=")
            l=loss[i,j]
            cuts.append(f"a{c1}{f+da+i} and b{c2}{g+db+j} and "
                        f"{M}>={l+2*da+db} and {N}>={l+3*da+2*db}")
    C0=sub(C0,read(disj(cuts)));assert C0
    ok=empty(C0);free(C0)
    print("uncovered valid pairs, top offset", (f,g),":", "EMPTY" if ok==1 else "NOT CERTIFIED")
    assert ok==1
print("domain-coverage input SHA256:",digest.hexdigest())

# Extract a reproducible example where checking only covers would give
# the wrong answer. Verify its complete local certificate a second way,
# directly by multiplying affine reflections into an explicit subword set.
def bits(m):
    while m:
        v=m&-m;yield v.bit_length()-1;m-=v
el=[(0,0,0)];ids={el[0]:0};L=[0];par=[None];words=[""]
for i,u in enumerate(el):
    if L[i]==68:break
    for s in range(3):
        v=step(u,s)
        if v not in ids:
            ids[v]=len(el);el.append(v);L.append(L[i]+1)
            par.append((i,s));words.append(words[i]+str(s))
down=[0]*len(el);up=[0]*len(el);J=[1]+[0]*(len(el)-1)
for i in range(1,len(el)):
    t,s=par[i]
    for v in [t]+[ids[step(el[j],s)] for j in bits(down[t])]:
        down[i]|=1<<v;up[v]|=1<<i
        if L[v]+1==L[i]:J[i]|=J[v]
    J[i]|=1<<i
example=None
for w in range(len(el)):
    P=0
    for x in bits(J[w]):
        if L[x]+(J[w]&up[x]).bit_count()>L[w]:P|=1<<x
    for x in bits(J[w]^P):
        hits=up[x]&P
        if hits and min(L[z]-L[x] for z in bits(hits))>1:
            example=x,w;break
    if example:break
assert example
x,w=example; S={el[0]}
for s in words[w]:
    S|={step(u,int(s)) for u in S}
assert S=={el[j] for j in bits(J[w])}
def inv(H):
    a,b,c,d=H;t=a*d-b*c
    return d*t,-b*t,-c*t,a*t
families={}
for H in F:
    for g,v in ((A,(2,-3)),(B,(-1,2))):
        s=fi[mm(mm(H,g),inv(H))];v=mv(H,v)
        if next(n for n in v if n)<0:v=tuple(-n for n in v)
        families[s]=v
def neighbors(u):
    a,b,h=u; ans=[]
    for s,(dx,dy) in sorted(families.items()):
        c,d=mv(F[s],(a,b))
        for X,Y,H in S:
            if H!=mt[s][h]:continue
            k,rem=divmod(X-c,dx) if dx else divmod(Y-d,dy)
            if rem==0 and (X-c,Y-d)==(k*dx,k*dy):
                ans.append(((X,Y,H),s,k))
    return ans
U=sorted((words[ids[v]],length(v)-L[x],s,k,len(neighbors(v))-L[w])
         for v,s,k in neighbors(el[x]) if length(v)>L[x])
print("illustrative NON-counterexample: words (x,w), lengths, interval size, d_w(x):",
      (words[x],words[w]),(L[x],L[w]),len(S),len(neighbors(el[x])))
print("every upward neighbor (word, gap, finite reflection index, k, defect):",U)
assert len(neighbors(el[x]))==L[w] and all(q==0 for _,d,_,_,q in U if d==1)
assert min(d for _,d,_,_,q in U if q>0)==3
```
