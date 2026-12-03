```python
from collections import Counter
from itertools import product
from functools import lru_cache
import numpy as np, time, hashlib

# Bit-slice the obstruction query over the 144 top residues. Geometry is
# always in actual dominant translation coordinates, NOT chart offsets.
src=r'''
import numpy as np
from itertools import product
from functools import lru_cache
I=(1,0,0,1); A=(-1,0,3,1); B=(1,1,0,-1); O=(1,0,-3,-1)
def mv(H,u):
 a,b,c,d=H;x,y=u;return a*x+b*y,c*x+d*y
def mm(H,K):
 a,b,c,d=H;e,f,g,h=K;return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def inv(H):
 a,b,c,d=H;t=a*d-b*c;return d*t,-b*t,-c*t,a*t
F=[I]
for H in F:
 for G in (A,B):
  M=mm(H,G)
  if M not in F:F.append(M)
fi={H:i for i,H in enumerate(F)}
mt=[[fi[mm(H,G)] for G in F] for H in F]
gen=((0,1,fi[O]),(0,0,fi[A]),(0,0,fi[B]))
def step(u,s):
 x,y,h=u;X,Y,j=gen[s];c,d=mv(F[h],(X,Y));return x+c,y+d,mt[h][j]
ff=[tuple(int(z<0) for z in mv(H,(1,1))) for H in F]
def obj(p,h,a,b):return (*mv(F[p],(a,b)),mt[p][h])
def chart(u):
 x,y,j=u;v=mv(F[j],(1,1))
 for p,H in enumerate(F):
  Q=inv(H)
  if min(mv(Q,(12*x+v[0],12*y+v[1])))>0:return p,fi[mm(Q,F[j])],*mv(Q,(x,y))
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
def leng(u):
 x,y,j=u;c,d=mv(F[j],(1,1))
 return sum(abs(i*x+k*y+(i*c+k*d)//12) for i,k in roots)
def dual(n,H):
 a,b=n;A,B,C,D=H;return a*A+b*C,a*B+b*D
ns=sorted({dual(n,H) for n in ((2,1),(3,2)) for H in F})
D=[tuple(max(dual(n,H)[i] for H in F) for i in (0,1)) for n in ns]
dirs={}
for H in F:
 for G,v in ((A,(2,-3)),(B,(-1,2))):
  s=fi[mm(mm(H,G),inv(H))];V=mv(H,v)
  dirs[s]=V if next(a for a in V if a)>0 else tuple(-a for a in V)
dirs=sorted(dirs.items())
@lru_cache(None)
def supp(w):
 if w==(0,0,0):return ((0,)*12,)+(None,)*11
 s=next(s for s in range(3) if leng(step(w,s))<leng(w))
 old=supp(step(w,s));G=gen[s];out=[]
 for h in range(12):
  k=mt[h][G[2]];X,Y=mv(F[k],G[:2]);u,v=old[h],old[k]
  if v is not None:v=tuple(t+i*X+j*Y for (i,j),t in zip(ns,v))
  out.append(v if u is None else u if v is None else tuple(map(max,u,v)))
 return tuple(out)
states=list(product(range(12),repeat=2))
off=np.array([leng(obj(p,h,*ff[h]))-10*ff[h][0]-6*ff[h][1] for p,h in states],dtype=np.int16)
pp=[[ns.index(dual(n,inv(H))) for n in ns] for H in F]
@lru_cache(None)
def table(a,b):
 loss=np.zeros((12,12,12,144),np.int8);valid=np.zeros((12,12,144),bool)
 for z,(p,h) in enumerate(states):
  if a<ff[h][0] or b<ff[h][1]:continue
  T=supp(obj(p,h,a,b))
  for r in range(12):
   for g in range(12):
    t=T[mt[r][g]]
    if t is None:continue
    valid[r,g,z]=True
    vals=[A*a+B*b-t[k] for (A,B),k in zip(D,pp[r])]
    assert min(vals)>=0 and max(vals)<=6
    loss[:,r,g,z]=vals
 return loss,valid
ends=[]; parallel=[]
for s,(dx,dy) in dirs:
 v=[i*dx+j*dy for i,j in ns]
 ends.append(tuple(tuple((i,sign*t) for i,t in enumerate(v) if sign*t>0) for sign in (1,-1)))
 parallel.append(tuple(i for i,t in enumerate(v) if not t))
@lru_cache(1200)
def delta(cap,key):
 loss,_=table(*cap)
 out=np.zeros((12,12,144),np.int8)
 for i,t,res in key:np.maximum(out,(loss[i]-res+t-1)//t,out=out)
 return out
@lru_cache(512)
def guard(cap,key):
 loss,valid=table(*cap);out=valid.copy()
 for i,v in key:
  if v<0:out[:]=False;break
  out &= loss[i]<=v
 return out
zmask=np.zeros((144,18),np.uint8)
f0=np.array([ff[g][0] for g in range(12)])
f1=np.array([ff[g][1] for g in range(12)])
def slack(v):
 a,b,c,d=v;return tuple(A*a+B*b-i*c-j*d for (A,B),(i,j) in zip(D,ns))
def ep(V,opt):
 e=min(V[i]//t for i,t in opt)
 return e,tuple((i,t,V[i]-t*e) for i,t in opt if V[i]-t*e<6)
def classify(a,b,c,d,raw=False):
 V=slack((a,b,c,d))
 if min(c,d,min(V))<0:return (zmask,zmask) if not raw else (np.zeros((12,12,144),bool),None)
 cap=min(3,a),min(3,b)
 def gd(indices):return guard(cap,tuple((i,V[i]) for i in indices if V[i]<6))
 member=gd(range(12))&((f0<=c)&(f1<=d))[None,:,None]
 degree=np.zeros((12,12,144),np.int16)
 for (s,_),opts,pa in zip(dirs,ends,parallel):
  (u,k),(v,j)=[ep(V,opt) for opt in opts]
  n=np.full(degree.shape,1+u+v,np.int16)
  n-=delta(cap,k);n-=delta(cap,j)
  np.maximum(n,0,out=n)
  n*=gd(pa)
  degree+=n[:,mt[s],:]
 q=degree-(10*a+6*b+off)
 assert not np.any(member&(q<0)),(a,b,c,d)
 if raw:return member,q
 return tuple(np.packbits(v.reshape(144,144),axis=1,bitorder="little") for v in (member,member&(q>0)))
def edge_rules():
 rows=[[] for _ in states];dirs0=dict(dirs);iv=[fi[inv(H)] for H in F]
 for i,(r,g) in enumerate(states):
  for j,(s,h) in enumerate(states):
   refl=mt[mt[s][h]][iv[mt[r][g]]]
   if refl not in dirs0:continue
   vx,vy=dirs0[refl];normal=(vy,-vx)
   u=dual(normal,F[r]);v=dual(normal,F[s])
   t,T=v[0]-u[0],v[1]-u[1];assert t*T>=0
   sig=-1 if t<0 or T<0 else 1;t*=sig;T*=sig
   for gap in (1,3):
    k=int(gap-off[j]+off[i])
    if k<0 or k%2:continue
    for m in range(k//2+1):
     n=k//2-m;dc,dd=2*m-n,2*n-3*m
     C=max(ff[g][0],ff[h][0]-dc);E=max(ff[g][1],ff[h][1]-dd)
     Z=-sig*(v[0]*dc+v[1]*dd);rem=Z-t*C-T*E
     if rem<0 or not t and not T and rem:continue
     if t and T and not any((rem-t*l)%T==0 for l in range(rem//t+1)):continue
     if bool(t)!=bool(T) and rem%(t or T):continue
     rows[i].append((gap,j,dc,dd,C,E,t,T,Z))
 return rows
rules=edge_rules()
@lru_cache(None)
def edges(c,d):
 c=min(c,3);d=min(d,7);out={}
 for i,row in enumerate(rules):
  for gap,j,dc,dd,C,E,t,T,Z in row:
   if c>=C and d>=E and t*c+T*d==Z:
    out.setdefault((dc,dd,gap),[]).append((i,j))
 # At fixed shift, several target residues can occur for the same source.
 # Split into injective-source batches for safe vectorized OR.
 ret=[]
 for key,pairs in out.items():
  bins=[]
  for i,j in pairs:
   for b in bins:
    if i not in b:break
   else:b={};bins.append(b)
   b[i]=j
  for b in bins:ret.append((*key,np.array(list(b)),np.array(list(b.values()))))
 return ret
'''
exec(src)
# Compare ALL classifications and short-edge rules against independent
# direct subword/deletion graphs on a complete small ball.
N=18; el=[(0,0,0)];ids={el[0]:0};L=[0];par=[None]
for i,u in enumerate(el):
    if L[i]==N:break
    for s in range(3):
        v=step(u,s)
        if v not in ids:
            ids[v]=len(el);el.append(v);L.append(L[i]+1);par.append((i,s))
def bits(m):
    while m:
        v=m&-m;yield v.bit_length()-1;m-=v
n=len(el);down=[0]*n;up=[0]*n;ideals=[1]+[0]*(n-1)
for i in range(1,n):
    t,s=par[i]
    for j in [t]+[ids[step(el[v],s)] for v in bits(down[t])]:
        down[i]|=1<<j;up[j]|=1<<i
        if L[i]==L[j]+1:ideals[i]|=ideals[j]
    ideals[i]|=1<<i
ch=[chart(u) for u in el]
ct=Counter()
cc=lru_cache(None)(lambda a,b,c,d:classify(a,b,c,d,True))
for v,(p,h,a,b) in enumerate(ch):
    for x,(r,g,c,d) in enumerate(ch):
        mem,q=cc(a,b,c,d); z=p*12+h
        assert mem[r,g,z]==bool(ideals[v]>>x&1)
        if mem[r,g,z]:
            assert q[r,g,z]==L[x]+(up[x]&ideals[v]).bit_count()-L[v]
            ct["degree comparisons"]+=1
    es=set()
    for dc,dd,gap,srcs,dsts in edges(a,b):
        for i,j in zip(srcs,dsts):
            if i==12*p+h and L[v]+gap<=N:
                es.add(ids[obj(*states[j],a+dc,b+dd)])
    assert es=={j for j in bits(up[v]) if L[j]-L[v]<=3}
    ct["short edges"]+=len(es)
print("independent comparisons:",dict(ct),"tops:",n)
# Benchmark bulk queries with nontrivial caps on both wall sectors.
points=set()
for k in range(12):
    for l in range(10):
        for m in range(7):
            points.add((k+2*m,l+1,k,l+3*m))
            points.add((k+2,l+2*m,k+m,l))
start=time.monotonic();sha=hashlib.sha256()
for v in sorted(points):
    J,P=classify(*v);sha.update(J);sha.update(P)
print("geometry classes:",len(points),"seconds:",round(time.monotonic()-start,3),
      "endpoint cache:",delta.cache_info(),"SHA256:",sha.hexdigest())
import zlib,base64
print("engine zlib/base85:",base64.b85encode(zlib.compress(src.encode(),9)).decode())
```
