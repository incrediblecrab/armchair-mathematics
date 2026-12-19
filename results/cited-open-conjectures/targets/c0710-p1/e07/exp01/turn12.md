```python
from itertools import combinations, product
from math import gcd, isqrt
from functools import lru_cache
from collections import Counter
import ctypes as C, tempfile, subprocess, os, shutil, time

@lru_cache(None)
def sf(v):
    assert v
    s=1
    for p in range(2,isqrt(abs(v))+1):
        while v%(p*p)==0: v//=p*p; s*=p
    return v,s

def options(I):
    for J in combinations(I,3):
        a,b,c=J; h=c-b; g=b-a
        X=sorted(set(I)-set(J))
        ds=[[sf(z) for z in [(x-c)*(x-b),(x-b)*(x-a),(x-c)*(x-a)]] for x in X]
        for i,j in product(range(3),repeat=2):
            D1,v1=ds[0][i]; D2,v2=ds[1][j]
            if D1!=1 and D2!=1 and D1!=D2: continue
            D=D2 if D1==1 else D1
            cases=[]
            for e,f in product((1,-1),repeat=2):
                if (e,f)<(e if D1==1 else -e, f if D2==1 else -f): continue
                qs=[]
                for x,s,dd,ss,k in zip(X,(v1,v2),(D1,D2),(e,f),(i,j)):
                    t=x-c
                    z,y=(s*ss,0) if dd==1 else (0,s*ss)
                    if k==0: qs.extend((2*(t+z),2*y,-(g+h)*(2*t+h+2*z),-2*(g+h)*y))
                    if k==1: qs.extend((2*(t+z),2*y,(g+h)*h,0))
                    if k==2: qs.extend((2*(t-z),-2*y,h*(-g-h-2*t+2*z),2*h*y))
                cases.append((D,*qs))
            yield J,(i,j),cases,(0,h,g+h)

def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sc(x,v):return (x[0]*v,x[1]*v)
def mul(x,y,D):return(x[0]*y[0]+D*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def descent_value(x,D):
    a,b=x
    if not b:
        if not a:return None
        r=sf(a)[0]
    else:
        n=a*a-D*b*b
        if n<0 or (w:=isqrt(n))**2!=n:return None
        r=sf(2*(a+w if a+w else a-w))[0]
    return min({r,sf(r*D)[0]},key=lambda j:(abs(j),j<0))
def prodclass(r,s,D):return descent_value((r*s,0),D)
def twists(cases,ts):
    D,*s=cases[0]
    q1=set();q2=set();joint={1}
    for t in ts:
        F,G=[(t*t+s[j]*t+s[j+2],s[j+1]*t+s[j+3]) for j in (0,4)]
        u,v=descent_value(F,D),descent_value(G,D)
        if u:q1.add(u)
        if v:q2.add(v)
        if u and v:joint.add(prodclass(u,v,D))
    def subgroup(gs):
        S={1}
        for v in gs:S|={prodclass(x,v,D) for x in S}
        return S
    # Delta_1=1. The second Selmer image contains the subgroup of the
    # evaluations of its monic factor at the trivial points of the second quartic.
    # Restrict further to twists with an explicit trivial-point lift on H.
    return sorted(joint&subgroup(q2),key=lambda j:(abs(j),j<0))

src=r'''
#include <cmath>
#include <numeric>
#include <cstdint>
using Z=int64_t;using L=__int128;
struct K{Z a,b;}; int D;
K operator+(K x,K y){return{x.a+y.a,x.b+y.b};}
K operator*(K x,K y){return{x.a*y.a+D*x.b*y.b,x.a*y.b+x.b*y.a};}
K operator*(K x,Z n){return{x.a*n,x.b*n};}
Z rt(L n){if(n<0 || !(MASK&(1ULL<<((unsigned)n&63))))return -1;
 Z z=(Z)sqrtl((long double)n);
 while((L)z*z>n)--z;while((L)(z+1)*(z+1)<=n)++z;
 return (L)z*z==n?z:-1;}
bool root(K v,K &y){
 if(!v.b){Z x=rt(v.a);if(x>=0){y={x,0};return true;}
 if(D!=1 && !(v.a%D) && (x=rt(v.a/D))>=0){y={0,x};return true;}return false;}
 Z t=rt((L)v.a*v.a-(L)D*v.b*v.b);if(t<0)return false;
 for(int i=0;i<2;i++){Z u=i?v.a-t:v.a+t;if(u<=0 || u%2)continue;
 Z x=rt(u/2);if(x>0 && v.b%(2*x)==0){y={x,v.b/(2*x)};return true;}}
 return false;}
extern "C" int get(int *in,int twist,int tier,Z*out){
 D=in[0]; K l={in[1],in[2]},m={in[3],in[4]},k={in[5],in[6]},n={in[7],in[8]};
 K T=(m+n)*-1, A=l*k+T*2, B=(m+n*-1)*(m+n*-1)+(l+k*-1)*(l*n+k*m*-1);
 K BB=(l*l+m*-4)*(k*k+n*-4);
 int count=0;
 auto pt=[&](int kind,K x,K y,int h){
 if(!y.a && !y.b)return;
 if(count<165){Z*p=out+6*count++;p[0]=kind;p[1]=x.a;p[2]=x.b;p[3]=y.a;p[4]=y.b;p[5]=h;}};
 for(int h=1;h<=(tier?6:3);h++){
 Z h2=h*h,h4=h2*h2;
 int R=(tier?220:55)/(h==1?1:2),V=D==1?0:(tier?19:6)/(h==1?1:2);
 for(int v=-V;v<=V;v++)for(int u=-R;u<=R;u++){
 if(std::gcd(std::gcd(u,v),h)!=1)continue;
 K x={u,v},y,t=x*x;
 K F=t+l*x*h+m*h2,G=t+k*x*h+n*h2;
 if(root(F*G*twist,y))pt(0,x,y,h);
 // Parameterize the twist as twist*y^2=x*(x^2+A*x+B).
 // Keep x small rather than swelling the coefficients by twist powers.
 for(int i=1;i<=2;i++){
 K a=i==1?A:A*-2,b=i==1?B:BB;
 if(root(x*(x*x+a*x*h2+b*h4)*twist,y))pt(i,x,y,h);
 }
 }}
 return count;}
'''
src=src.replace('MASK',hex(sum(1<<r for r in {i*i%64 for i in range(64)}))+'ULL')
ps=[p for p in range(5,450) if all(p%d for d in range(2,isqrt(p)+1))]
qr={p:[0 if i==0 else 1 if pow(i,(p-1)//2,p)==1 else -1 for i in range(p)] for p in ps}
@lru_cache(None)
def roots(v,p):return tuple(j for j in range(p) if j*j%p==v%p and j)
@lru_cache(maxsize=60000)
def order(p,A,B):return p+1+sum(qr[p][(x*(x*x+A*x+B))%p] for x in range(p))

@lru_cache(None)
def blocked(case,delta,tier):
    D,*s=case
    l,m,k,n=(tuple(s[i:i+2]) for i in (0,2,4,6))
    def M(x,y):return mul(x,y,D)
    T=sc(add(m,n),-1)
    A=add(M(l,k),sc(T,2))
    diff=add(m,sc(n,-1))
    B=add(M(diff,diff),M(add(l,sc(k,-1)),add(M(l,n),sc(M(k,m),-1))))
    BB=M(add(M(l,l),sc(m,-4)),add(M(k,k),sc(n,-4)))
    assert BB==add(M(A,A),sc(B,-4))
    out=(C.c_int64*(6*165))()
    count=get((C.c_int*9)(*case),delta,tier,out)
    pts=sorted({tuple(out[6*i:6*i+6]) for i in range(count)})
    goal=1 if D==1 else 2
    if len(pts)<goal:return False
    soluble=delta==1
    for kind,u,v,z,w,h in pts:
        x=(u,v); y=(z,w)
        if not kind:
            F,G=[add(add(M(x,x),sc(M(L,x),h)),sc(N,h*h)) for L,N in ((l,m),(k,n))]
            rhs=M(F,G);soluble=True
        else:
            a,b=(A,B) if kind==1 else (sc(A,-2),BB)
            rhs=M(x,add(add(M(x,x),sc(M(a,x),h*h)),sc(b,h**4)))
        assert M(y,y)==sc(rhs,delta)
    if not soluble:return False
    rows={ell:[] for ell in (3,5,7)};nt=set()
    for p in ps:
        rr=roots(delta,p)
        if not rr:continue
        dr=rr[0]
        for emb in ((0,) if D==1 else roots(D,p)):
            def red(x):return (x[0]+emb*x[1])%p
            a,b=red(A),red(B)
            if not (b*(a*a-4*b))%p:continue
            N=order(p,a,b)
            def plus(P,Q):
                if P is None:return Q
                if Q is None:return P
                x,y=P;z,w=Q
                if x==z:
                    if not (y+w)%p:return
                    t=(3*x*x+2*a*x+b)*pow(2*y,-1,p)
                else:t=(w-y)*pow(z-x,-1,p)
                u=(t*t-a-x-z)%p
                return u,(t*(x-u)-y)%p
            def times(i,P):
                T=None
                while i:
                    if i&1:T=plus(T,P)
                    i//=2
                    if i:P=plus(P,P)
                return T
            ev=[]
            for kind,u,v,z,w,h in pts:
                if h%p==0:break
                ih=pow(h,-1,p);x=red((u,v));y=red((z,w))*pow(dr,-1,p)%p
                if kind==0:
                    t=x*ih%p;y=y*ih*ih%p
                    l0,m0,k0,n0=map(red,(l,m,k,n))
                    bb=(l0+k0)%p;dd=(l0*n0+k0*m0)%p
                    half=bb*pow(2,-1,p)%p
                    u0=(half*half-(m0+n0+l0*k0))%p
                    def image(Y):
                        U=(2*(Y+t*t)+bb*t)%p
                        return (U+m0+n0)%p,((U-u0)*2*t+half*U+dd)%p
                    P=image(y);Q=image(-y)
                    P=plus(P,(Q[0],-Q[1]))
                else:
                    x=x*ih**2%p;y=y*ih**3%p
                    if kind==1:P=(x,y)
                    elif not x:P=None
                    else:P=((y*pow(2*x,-1,p))**2%p,
                            (y*(1-red(BB)*pow(x*x,-1,p))*pow(8,-1,p))%p)
                if P is not None:assert (P[1]**2-P[0]*(P[0]**2+a*P[0]+b))%p==0
                ev.append(P)
            if len(ev)!=len(pts):continue
            for ell,base in rows.items():
                if p==ell:continue
                if N%ell: nt.add(ell)
                elif len(base)<goal:
                    V=[times(N//ell,P) for P in ev]
                    R=next((x for x in V if x is not None),None)
                    if R is not None:
                        tab={times(j,R):j for j in range(ell)}
                        row=[tab[x] for x in V]
                        for pivot,old in base:
                            t=row[pivot];row=[(x-t*y)%ell for x,y in zip(row,old)]
                        if any(row):
                            i=next(i for i,v in enumerate(row) if v);inv=pow(row[i],-1,ell)
                            base.append((i,[x*inv%ell for x in row]))
                if len(base)==goal and ell in nt:return True
    return False

def canon(I):
    return min(I,tuple(I[-1]-x for x in I[::-1]))
targets=[(0,1,7,16,18),(0,2,3,10,17),(0,1,2,5,15),(0,1,9,17,18),(0,4,5,11,17),
         (0,3,5,6,10),(0,1,2,5,7)]
P={canon((0,)+s) for s in combinations(range(1,19),4) if gcd(*s)==1 and s[-1]>=12}
opts={I:list(options(I)) for I in P|set(targets)}
start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    so=os.path.join(td,'search.so')
    subprocess.run([shutil.which('g++') or 'clang++','-x','c++','-std=c++17','-O3','-march=native',
                    '-shared','-fPIC','-o',so,'-'],input=src,text=True,check=True)
    lib=C.CDLL(so);get=lib.get
    get.argtypes=[C.POINTER(C.c_int),C.c_int,C.c_int,C.POINTER(C.c_int64)]
    done=Counter();new=[]
    for I in targets+sorted(P-set(targets),key=lambda I:(len(opts[I]),I)):
        if time.monotonic()-start>235:break
        O=opts[I]
        if not O:continue
        cert=[];fails=[]
        for J,ij,cases,ts in O:
            ds=twists(cases,ts)
            val=next((d for d in ds if all(blocked(case,d,0) or blocked(case,d,1) for case in cases)),None)
            if val is None:
                fails.append((J,ij,ds))
                if I not in targets:break
            else:cert.append(val)
        done[len(O)]+=1
        if I in targets:print("TARGET",I,"blocked",cert,"remaining",fails,flush=True)
        if not fails:
            new.append(I)
            print("ALL-BLOCKED",','.join(map(str,I[1:])),"twists",cert,flush=True)
    print("tried",sum(done.values()),"fully blocked",len(new),"elapsed",round(time.monotonic()-start,1))
```
