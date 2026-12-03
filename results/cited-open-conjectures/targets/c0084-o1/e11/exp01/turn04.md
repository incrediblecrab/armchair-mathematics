```python
from collections import Counter
import ctypes as C, ctypes.util, hashlib, time

# Generate the parametric interval tables from scratch by the support-function
# version of the subword recurrence. Then verify the SET recurrence, not just
# the supports, using exact integer feasibility on both unbounded tails.
base = r'''
from functools import lru_cache
I=(1,0,0,1); A=(-1,0,3,1); B=(1,1,0,-1); O=(1,0,-3,-1)
def mv(H,u):
    a,b,c,d=H; x,y=u
    return a*x+b*y,c*x+d*y
def mm(H,K):
    a,b,c,d=H; e,f,g,h=K
    return a*e+b*g,a*f+b*h,c*e+d*g
''' # Replace the matrix product below; all subsequent arithmetic is integer.
base=base[:base.index('    return a*e+b*g,a*f+b*h,c*e+d*g\n')]+r'''    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def inv(H):
    a,b,c,d=H; t=a*d-b*c
    return d*t,-b*t,-c*t,a*t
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
def top(p,h,a,b):
    c,d=mv(F[h],(1,1))
    return (*mv(F[p],(a+int(c<0),b+int(d<0))),mt[p][h])
def chart(u):
    x,y,j=u; c,d=mv(F[j],(1,1))
    for p,P in enumerate(F):
        Q=inv(P); X,Y=mv(Q,(12*x+c,12*y+d))
        if min(X,Y)>0: break
    h=fi[mm(Q,F[j])]; C,D=mv(F[h],(1,1)); X,Y=mv(Q,(x,y))
    return p,h,X-int(C<0),Y-int(D<0)
R=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
def leng(u):
    x,y,j=u; c,d=mv(F[j],(1,1))
    return sum(abs(i*x+k*y+(i*c+k*d)//12) for i,k in R)
def dual(n,H):
    a,b=n; A,B,C,D=H
    return a*A+b*C,a*B+b*D
ns=sorted({dual(n,H) for n in ((2,1),(3,2)) for H in F})
D=tuple(tuple(max(dual(n,H)[i] for H in F) for n in ns) for i in (0,1))
def shift(P,d):
    if P is None: return
    x,y=d
    return tuple(k+i*x+j*y for (i,j),k in zip(ns,P))
def join(P,Q):
    if P is None: return Q
    if Q is None: return P
    return tuple(map(max,P,Q))
@lru_cache(None)
def supp(w):
    if w==(0,0,0): return ((0,)*12,)+(None,)*11
    s=next(s for s in range(3) if leng(step(w,s))<leng(w))
    old=supp(step(w,s)); G=gen[s]
    return tuple(join(old[h],shift(old[mt[h][G[2]]],mv(F[mt[h][G[2]]],G[:2]))) for h in range(12))
def form(p,h,a,b):
    da=max(0,a-2); db=max(0,b-2)
    T=supp(top(p,h,a-da,b-db))
    return tuple(None if q is None else tuple(k+da*i+db*j for k,i,j in zip(q,*D)) for q in T)
'''
exec(base)
import base64,zlib
print("regenerator (zlib/base85):",base64.b85encode(zlib.compress(base.encode(),9)).decode(),flush=True)
lib=C.CDLL(ctypes.util.find_library("isl"))
def fun(n,ret,*args):
    f=getattr(lib,"isl_"+n); f.restype=ret; f.argtypes=args; return f
ptr=C.c_void_p
ctx=fun("ctx_alloc",ptr)()
rd=fun("set_read_from_str",ptr,ptr,C.c_char_p)
empty=fun("set_is_empty",C.c_int,ptr)
free=fun("set_free",ptr,ptr)
queries=hashlib.sha256()
stat=Counter()
@lru_cache(None)
def hole(T,U,V,ta,tb):
    # All three polygons have identical parameter slopes in this chart cell.
    ii=[i for i in range(12) if U[i]<T[i]]
    jj=[i for i in range(12) if V[i]<T[i]]
    if not ii or not jj: return False
    def lin(n):
        i,j=ns[n]
        return f"({i}x+{j}y-{D[0][n] if ta else 0}a-{D[1][n] if tb else 0}b)".replace("+-","-")
    X=[lin(i) for i in range(12)]
    formula=("{ [x,y,a,b] : a>=0 and b>=0 and "
             +" and ".join(f"{r}<={t}" for r,t in zip(X,T))
             +" and ("+" or ".join(f"{X[i]}>{U[i]}" for i in ii)+")"
             +" and ("+" or ".join(f"{X[i]}>{V[i]}" for i in jj)+") }")
    queries.update((formula+"\n").encode())
    P=rd(ctx,formula.encode()); assert P,formula
    e=empty(P); free(P); assert e in (0,1)
    stat["distinct mixed polygon queries"]+=1
    return not e

def check(p,h,a,b,cap=4):
    w=top(p,h,a,b); T=form(p,h,a,b)
    if leng(w)==0:
        assert T==supp(w); return
    s=next(s for s in range(3) if leng(step(w,s))<leng(w))
    w1=step(w,s); pp,hh,aa,bb=chart(w1); G=gen[s]; old=form(pp,hh,aa,bb)
    # Certify the predecessor chart and its support slopes on the whole cell.
    # A translated point stays in its base chamber if both derivatives in
    # dominant coordinates are nonnegative. Then chart coordinates are affine.
    for i,tail in enumerate((a==cap,b==cap)):
        if not tail: continue
        di=(int(i==0),int(i==1)); V=mv(inv(F[pp]),mv(F[p],di))
        assert min(V)>=0 and (not V[0] or aa>=2) and (not V[1] or bb>=2),(p,h,a,b,pp,hh,aa,bb,V)
        sl=tuple(V[0]*i0+V[1]*i1 for i0,i1 in zip(*D))
        assert sl==D[i]
        # Length on both chambers is affine: each strip has constant weak
        # sign because the test point stays inside that chamber.
        assert leng(step(top(p,h,a+di[0],b+di[1]),s))==leng(w1)+(10,6)[i]
        assert leng(top(p,h,a+di[0],b+di[1]))==leng(w)+(10,6)[i]
    for j,t in enumerate(T):
        k=mt[j][G[2]]; u=old[j]; v=shift(old[k],mv(F[k],G[:2]))
        assert t==join(u,v),(p,h,a,b,s,j,t,u,v)
        stat["set recurrences"]+=1
        if t==u or t==v: continue
        stat["nonnested"]+=1
        assert not hole(t,u,v,a==cap,b==cap),(p,h,a,b,j,t,u,v)
    stat["nonidentity top cells"]+=1
start=time.time()
for p in range(12):
    for h in range(12):
        for a in range(5):
            for b in range(5): check(p,h,a,b)
print("exact set-recurrence results:",dict(stat), "seconds:",round(time.time()-start,2))
print("mixed query input SHA256 (regenerate with the loop above):",queries.hexdigest())
print("normals:",ns,"support increment vectors:",D)
```
