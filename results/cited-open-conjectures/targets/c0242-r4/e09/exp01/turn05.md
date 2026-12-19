```python
from math import gcd, isqrt
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from time import monotonic
from mpmath import iv
from sympy import Matrix, Poly, cyclotomic_poly, symbols
import sympy.polys.matrices.lll as lll

lll.mfloor = lambda x: x.numerator // x.denominator
iv.dps = 65

# Exact sphere enumeration using an integer approximation to the triangular
# Gram-Schmidt coordinates, with the entire rounding error added to the radius.
src = r"""
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cstdint>
using I=__int128_t;
using L=long long;
constexpr int D=50;
int d,W,K,m,r,deg;
L U[D][D],B[D][D+2],x[D],rem[D][D],v[D],lim,Z[D];
unsigned long long nodes=0,leaves=0,tern=0,nonzero=0,cap;
bool complete=true;
void visit(int k,I budget){
    if(++nodes>cap){complete=false;return;}
    if(k<0){
        ++leaves; int weight=0;
        for(int j=0;j<d;j++){
            L a=0;
            for(int i=0;i<d;i++)a+=x[i]*B[i][j];
            if(a%K) std::abort();
            v[j]=a/K;
            if(v[j]<-1||v[j]>1)return;
            weight+=v[j]!=0;
        }
        if(!weight||weight>W)return;
        for(int j=d;j<d+2;j++){
            L a=0;
            for(int i=0;i<d;i++)a+=x[i]*B[i][j];
            if(std::abs(a)>K+(501*weight+999)/1000)return;
        }
        ++tern;
        for(int q=0;q<deg;q++){
            L a=0;
            for(int j=0;j<d;j++)a+=v[j]*rem[j][q];
            if(a){++nonzero;break;}
        }
        return;
    }
    I t=0;
    for(int j=k+1;j<d;j++)t+=I(U[k][j])*x[j];
    L p=U[k][k];
    L z=(L)(-t/p);
    I a=t+I(z)*p;
    if(2*a>p){--z;a-=p;}else if(2*a < -p){++z;a+=p;}
    auto attempt=[&](L y,I b){
        if(b*b>budget)return false;
        if(std::abs(y)<=Z[k]){
            x[k]=y;
            visit(k-1,budget-b*b);
        }
        return true;
    };
    if(!attempt(z,a)||!complete)return;
    for(L j=1;complete;j++){
        bool left=attempt(z-j,a-I(j)*p);
        if(!complete)return;
        bool right=attempt(z+j,a+I(j)*p);
        if(!left&&!right)break;
    }
}
int main(){
    if(scanf("%d%d%d%d%d%d%lld%llu",&m,&r,&d,&deg,&W,&K,&lim,&cap)!=8)return 1;
    for(int i=0;i<d;i++)for(int j=0;j<d;j++)scanf("%lld",&U[i][j]);
    for(int i=0;i<d;i++)for(int j=0;j<d+2;j++)scanf("%lld",&B[i][j]);
    for(int i=0;i<d;i++)for(int j=0;j<deg;j++)scanf("%lld",&rem[i][j]);
    for(int i=0;i<d;i++)scanf("%lld",&Z[i]);
    visit(d-1,I(lim)*lim);
    printf("%s nodes=%llu leaves=%llu ternaries=%llu nonzero_leading=%llu\n",
           complete?"complete":"partial",nodes,leaves,tern,nonzero);
}
""".replace("rem[D][D]", "rem[D][100]")

def csqrt(q):
    t = isqrt(q.numerator // q.denominator)
    return t + (t*t*q.denominator < q.numerator)

def test(exe,m,r,h,upper,cap):
    start=monotonic()
    W=(m*m//4)//(m-gcd(r,m))
    reps=[j for j in range(m) if j<(h-j)%m]
    K,d=128,len(reps)
    cols=[]
    for j in reps:
        row=[]
        for f,b in zip((r,r-1),upper):
            u=K*iv.sin(iv.pi*f*(2*j-h)/m)/iv.mpf(b)
            a=int(u.mid)
            if (u-a).a>iv.mpf("0.5"): a+=1
            if (u-a).b<iv.mpf("-0.5"): a-=1
            assert abs(u-a).b<=iv.mpf("0.501")
            row.append(a)
        cols.append(row)
    A=Matrix([[K*int(i==j) for j in range(d)]+cols[i] for i in range(d)])
    B=A.lll(delta=Fraction(97,100))
    G=[[int(x) for x in row] for row in (B*B.T).tolist()]
    det=[1]; H=[]
    for k in range(d):
        p=G[k][k]
        H.append(G[k][k:].copy())
        for i in range(k+1,d):
            for j in range(i,d):
                G[i][j]=G[j][i]=(p*G[i][j]-G[k][i]*G[k][j])//det[-1]
        det.append(p)
    assert det[-1]==K**(2*d-4)*((K*K+sum(a*a for a,b in cols))*
                        (K*K+sum(b*b for a,b in cols))-sum(a*b for a,b in cols)**2)
    B=[[int(v) for v in row] for row in B.tolist()]
    for row in B:
        assert all(v%K==0 for v in row[:d])
        assert all(row[d+t]==sum(row[i]//K*cols[i][t] for i in range(d)) for t in (0,1))
    R2=W*K*K+2*(K+(501*W+999)//1000)**2
    Z=[0]*d
    for i in reversed(range(d)):
        q=det[i+1]
        Z[i]=csqrt(Fraction(R2*det[i],q))+sum(abs(t)*v for t,v in zip(H[i][1:],Z[i+1:]))//q+1
    # True row i of the triangular coordinate matrix is H[i]/sqrt(det[i]*det[i+1]).
    # Round each scaled entry toward zero, with error <1. For |x_j|<=Z_j,
    # its total Euclidean error is bounded by E.
    E=csqrt(Fraction(sum(sum(Z[i:])**2 for i in range(d))))
    Q=max(1000,100*E)
    U=[]
    for i in range(d):
        prod=det[i]*det[i+1]
        U.append([0]*i+[(-1 if a<0 else 1)*isqrt((a*Q)**2//prod) for a in H[i]])
    lim=csqrt(Fraction(R2*Q*Q))+E
    assert lim<2**60 and max(map(max,([abs(t) for t in row] for row in U)))<2**62
    # Exact remainder of the antisymmetric word modulo the leading cyclotomic.
    order=m//gcd(m,r)
    X=symbols('X')
    phi=Poly(cyclotomic_poly(order,X),X)
    deg=phi.degree()
    rem=[]
    for j in reps:
        p=Poly(X**j-X**((h-j)%m),X).rem(phi)
        rem.append([int(p.nth(t)) for t in range(deg)])
    data=[m,r,d,deg,W,K,lim,cap]
    for mat in (U,B,rem): data.extend(x for row in mat for x in row)
    data.extend(Z)
    result=run([exe],input=" ".join(map(str,data)),capture_output=True,text=True,check=True)
    print(m,"axis",h,"W",W,result.stdout.strip(),"seconds",round(monotonic()-start,2),flush=True)

with TemporaryDirectory() as tmp:
    path=Path(tmp)/"enum.cpp"
    path.write_text(src)
    exe=str(Path(tmp)/"enum")
    run(["g++","-O3","-std=c++17",str(path),"-o",exe],check=True)
    for m,r,bounds in [(85,42,("7.71e-13","3.21e-8")),
                       (87,43,("3.65e-12","9.11e-8")),
                       (89,44,("1.56e-11","2.42e-7")),
                       (91,45,("6.04e-11","6.02e-7")),
                       (92,45,("4.08e-15","6.28e-9")),
                       (93,46,("2.16e-10","1.42e-6")),
                       (94,46,("2.09e-14","1.77e-8")),
                       (95,47,("7.09e-10","3.16e-6")),
                       (96,47,("9.71e-14","4.64e-8"))]:
        for h in range(1+(m%2==0)):
            test(exe,m,r,h,bounds,100_000_000)
```
