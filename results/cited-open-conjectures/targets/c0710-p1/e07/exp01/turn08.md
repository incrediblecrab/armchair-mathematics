```python
from itertools import combinations, product
from functools import lru_cache
from math import gcd,isqrt
from collections import Counter
import os,subprocess,tempfile,shutil,ctypes as ct,time

def norm(J):
    m=min(J);g=gcd(*(i-m for i in J))
    return tuple(sorted((i-m)//g for i in J))
def canon(J):
    I=norm(J)
    return min(I,tuple(I[-1]-x for x in I[::-1]))
@lru_cache(None)
def sf(v):
    u=1
    for p in range(2,isqrt(abs(v))+1):
        while v%(p*p)==0:v//=p*p;u*=p
    return v,u

def options(I):
    for J in combinations(I,3):
        a,b,c=J;g,h=b-a,c-b
        X=sorted(set(I)-set(J))
        ds=[[sf(z) for z in [(x-c)*(x-b),(x-b)*(x-a),(x-c)*(x-a)]] for x in X]
        for i,j in product(range(3),repeat=2):
            D1,v1=ds[0][i];D2,v2=ds[1][j]
            if D1!=1 and D2!=1 and D1!=D2:continue
            D=D2 if D1==1 else D1
            cases=[]
            for e,f in product((1,-1),repeat=2):
                if (e,f)<(e if D1==1 else -e,f if D2==1 else -f):continue
                qs=[]
                for x,s,dd,ss,k in zip(X,(v1,v2),(D1,D2),(e,f),(i,j)):
                    t=x-c
                    z,y=(s*ss,0) if dd==1 else (0,s*ss)
                    if k==0:qs.extend((2*(t+z),2*y,-(g+h)*(2*t+h+2*z),-2*(g+h)*y))
                    if k==1:qs.extend((2*(t+z),2*y,(g+h)*h,0))
                    if k==2:qs.extend((2*(t-z),-2*y,h*(-g-h-2*t+2*z),2*h*y))
                cases.append((D,*qs))
            yield cases

P={canon((0,)+s) for s in combinations(range(1,19),4)}
seeds=[(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),(0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11),
       (0,1,2,7,12,15),(0,1,6,8,11,19,23),(0,1,3,11,17,22,23,30),
       (0,2,4,13,14,19,30,33,41),(0,2,7,14,17,24,37,40,43,48)]
named={canon(J) for S in seeds for J in combinations(S,5)}
opts={I:list(options(I)) for I in P}
print("options histogram",sorted(Counter(map(len,opts.values())).items()),flush=True)
src=r'''
#include <algorithm>
#include <cmath>
#include <numeric>
#include <cstdint>
using Z=int64_t;using L=__int128;
struct K {Z a,b;};
int D;
K operator+(K x,K y){return{x.a+y.a,x.b+y.b};}
K operator-(K x,K y){return{x.a-y.a,x.b-y.b};}
K operator*(K x,K y){return{x.a*y.a+D*x.b*y.b,x.a*y.b+x.b*y.a};}
K operator*(K x,Z y){return{x.a*y,x.b*y};}
Z rt(L n){
  if(n<0)return -1;
  static const unsigned long long qr=0x202021202030213ULL;
  if(!(qr&(1ULL<<((unsigned)n&63))))return -1;
  Z x=(Z)sqrtl((long double)n);
  while((L)x*x>n)--x;
  while((L)(x+1)*(x+1)<=n)++x;
  return (L)x*x==n?x:-1;
}
bool root(K v,K &y){
 if(!v.b){Z x=rt(v.a);if(x>=0){y={x,0};return true;}
  if(D!=1 && !(v.a%D) && (x=rt(v.a/D))>=0){y={0,x};return true;}return false;}
 Z t=rt((L)v.a*v.a-(L)D*v.b*v.b);
 if(t<0)return false;
 for(int s:{1,-1}){
   Z u=v.a+s*t;if(u<=0 || (u&1))continue;
   Z x=rt(u/2);if(x>0 && v.b%(2*x)==0){y={x,v.b/(2*x)};return true;}
 }
 return false;
}
extern "C" int get(int *in,int tier,Z*out){
 D=in[0];K l={in[1],in[2]},m={in[3],in[4]},k={in[5],in[6]},n={in[7],in[8]};
 K b=l+k,c=m+n+l*k,d=l*n+k*m,e=m*n;
 K half={b.a/2,b.b/2},u0=half*half-c,aa=c,bb=b*d-e*4,cc=d*d+u0*e*4,T=(m+n)*-1;
 int count=0;
 auto pt=[&](K X,K Y,int H){
   if(!Y.a && !Y.b)return;
   for(int i=0;i<count;i++)if(out[i*5]==X.a && out[i*5+1]==X.b && out[i*5+4]==H &&
     ((out[i*5+2]==Y.a && out[i*5+3]==Y.b)||(out[i*5+2]==-Y.a && out[i*5+3]==-Y.b)))return;
   if(count<65){Z *p=out+5*count++;p[0]=X.a;p[1]=X.b;p[2]=Y.a;p[3]=Y.b;p[4]=H;}
 };
 pt(u0,half*u0+d,1);
 for(int H=1;H<=(tier?7:3);H++){
  int R=(tier?240:65)/(H==1?1:2),V=D==1?0:(tier?19:6)/(H==1?1:2);
  for(int v=-V;v<=V;v++)for(int u=-R;u<=R;u++){
   if(std::gcd(std::gcd(u,v),H)!=1)continue;
   K t={u,v},t2=t*t,h1=t2+l*t*H+m*(H*H),h2=t2+k*t*H+n*(H*H),y;
   if(root(h1*h2,y)){
    K U=(y+t2)*2+b*t*H;
    K V=(U-u0*(H*H))*t*2+(half*U+d*(H*H))*H;
    pt(U,V,H);
   }
  }
  Z H2=H*H,H4=H2*H2,H6=H2*H4;
  R=(tier?500:100)/(H==1?1:2);V=D==1?0:(tier?20:5)/(H==1?1:2);
  for(int v=-V;v<=V;v++)for(int u=-R;u<=R;u++){
   if(std::gcd(std::gcd(u,v),H)!=1)continue;
   for(K O:{T,K{0,0}}){
    K X=O*H2+K{u,v},Y;
    if(root(((X+aa*H2)*X+bb*H4)*X+cc*H6,Y))pt(X,Y,H);
   }
  }
 }
 return count;
}
'''
ps=[p for p in range(5,206) if all(p%i for i in range(2,isqrt(p)+1))]
QR={p:[0 if i==0 else 1 if pow(i,(p-1)//2,p)==1 else -1 for i in range(p)] for p in ps}
@lru_cache(None)
def embeddings(D,p):
    return [0] if D==1 else [i for i in range(1,p) if (i*i-D)%p==0]
@lru_cache(maxsize=60000)
def order(p,a,b,c):return p+1+sum(QR[p][(((x+a)*x+b)*x+c)%p] for x in range(p))
@lru_cache(None)
def certified(case,tier):
    D,*s=case
    l,m,k,n=(s[i:i+2] for i in range(0,8,2))
    def add(x,y):return(x[0]+y[0],x[1]+y[1])
    def mul(x,y):return(x[0]*y[0]+D*x[1]*y[1],x[1]*y[0]+x[0]*y[1])
    def sc(x,i):return(x[0]*i,x[1]*i)
    b=add(l,k);c=add(add(m,n),mul(l,k));d=add(mul(l,n),mul(k,m));e=mul(m,n)
    h=(b[0]//2,b[1]//2);u=add(mul(h,h),sc(c,-1))
    abc=c,add(mul(b,d),sc(e,-4)),add(mul(d,d),sc(mul(u,e),4))
    out=(ct.c_int64*(5*65))()
    count=get((ct.c_int*9)(*case),tier,out)
    pts=[tuple(out[5*i:5*i+5]) for i in range(count)]
    goal=1 if D==1 else 2
    if len(pts)<goal:return False
    for X,Z,Y,W,H in pts:
        x=(X,Z);y=(Y,W)
        assert mul(y,y)==add(mul(add(mul(add(x,sc(abc[0],H**2)),x),sc(abc[1],H**4)),x),sc(abc[2],H**6))
    rows={l:[] for l in (3,5,7)};nt=set()
    for p in ps:
        for s in embeddings(D,p):
            a,b,c=[(x+s*y)%p for x,y in abc]
            if not (a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c)%p:continue
            N=order(p,a,b,c)
            def plus(P,Q):
                if P is None:return Q
                if Q is None:return P
                x,y=P;z,w=Q
                if x==z:
                    if not (y+w)%p:return
                    t=(3*x*x+2*a*x+b)*pow(2*y,-1,p)
                else:t=(w-y)*pow(z-x,-1,p)
                v=(t*t-a-x-z)%p
                return v,(t*(x-v)-y)%p
            def times(i,P):
                T=None
                while i:
                    if i&1:T=plus(T,P)
                    i//=2
                    if i:P=plus(P,P)
                return T
            for ell,base in rows.items():
                if p==ell:continue
                if N%ell:nt.add(ell)
                elif len(base)<goal:
                    V=[]
                    for x,z,y,w,H in pts:
                        if H%p==0:
                            break
                        h=pow(H,-1,p)
                        V.append(times(N//ell,((x+s*z)*h*h%p,(y+s*w)*h**3%p)))
                    if len(V)!=len(pts):continue
                    R=next((v for v in V if v is not None),None)
                    if R is None:continue
                    tab={times(i,R):i for i in range(ell)}
                    v=[tab[x] for x in V]
                    for pivot,row in base:
                        f=v[pivot];v=[(x-f*y)%ell for x,y in zip(v,row)]
                    if any(v):
                        i=next(i for i,x in enumerate(v) if x);inv=pow(v[i],-1,ell)
                        base.append((i,[x*inv%ell for x in v]))
                if len(base)==goal and ell in nt:return True
    return False

# Verify the quadratic-residue mask rather than assuming a bit trick.
mask=sum(1<<r for r in {j*j%64 for j in range(64)})
src=src.replace('0x202021202030213ULL',hex(mask)+'ULL')
start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    so=os.path.join(td,'points.so')
    subprocess.run([shutil.which('g++') or 'clang++','-x','c++','-std=c++17',
                    '-O3','-march=native','-shared','-fPIC','-o',so,'-'],input=src,text=True,check=True)
    lib=ct.CDLL(so);get=lib.get
    get.argtypes=[ct.POINTER(ct.c_int),ct.c_int,ct.POINTER(ct.c_int64)]
    done=Counter();new=[]
    todo=sorted((I for I in P-named if I[-1]>=12 and opts[I]),key=lambda I:(len(opts[I]),I))
    for I in todo:
        if time.monotonic()-start>232:break
        O=opts[I]
        if all(all(certified(case,0) or certified(case,1) for case in cases) for cases in O):
            new.append(I)
            print("ALL DELTA=1 RANK-BLOCKED",I,len(O),flush=True)
        done[len(O)]+=1
    print("tried by number of options",sorted(done.items()),"new classes",len(new),
          "elapsed",round(time.monotonic()-start,1),flush=True)
```
