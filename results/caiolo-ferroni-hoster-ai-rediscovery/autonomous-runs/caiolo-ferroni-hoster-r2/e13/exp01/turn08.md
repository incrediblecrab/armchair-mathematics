```python
from functools import cache
from math import comb
from pathlib import Path
from collections import Counter
import tempfile, subprocess, time
import sympy as sp
from sympy.polys.euclidtools import dup_discriminant

@cache
def G(q,i,j):
    return 1 if j in (0,i) else G(q,i-1,j-1)+q**j*G(q,i-1,j)

def add(A,B,c):
    for j,b in enumerate(B): A[j]+=c*b

@cache
def step(P,e,last):
    b=e-last
    A=[0]*(len(P)+b//2)
    for k in range(b//2+1):
        m=(-1)**(e+1+k)*comb(b-k,k)
        for j,c in enumerate(P): A[k+j]+=m*c
    return tuple(A)

@cache
def prod(q,i,k):
    if not i+k: return (1,)
    A=[0]*(1+(i+k)//2)
    for j in range(i+1):
        for z in range(k+1):
            e=i+k-j-z
            if e: add(A,step(prod(q,j,z),e,0),G(q,i,j)*comb(k,z))
    return tuple(A)

@cache
def low(q,a,k,b,cap,last):
    A=[0]*(1+(b-last)//2)
    for j in range(cap+1): add(A,step(prod(q,j,k),b-j-k,last),G(q,a,j))
    return tuple(A)

@cache
def single(q,a,s,l,p):
    b=a+s+l; A=[0]*(1+b//2)
    cap=a if p<s else a-1-(p-s)
    for z in range(l+1):
        add(A,low(q,a,p+z,b,cap,0),comb(l,z))
        if z<l: add(A,step(single(q,a,s,z,p),l-z,0),comb(l,z))
    return tuple(A)

def table(q,a,s,h):
    r=a+s+h; T={}
    for p in range(a+s):
        for z in range(min(a+h,r-p)):
            c=a if p<s and z<h else a-1-max(0,p-s)-max(0,z-h)
            A=list(low(q,a,p+z,r,c,1))
            if z<h: add(A,step(single(q,a,s,z,p),h-z,1),1)
            if p<s: add(A,step(single(q,a,h,p,z),s-p,1),1)
            if any(A): T[p,z]=tuple(A)
    return T

def misses(q):
    cut={5:(99,8,9,9,9,10,10,10,10),7:(99,8,9,9,9,9,10,10,10),
         9:(99,8,8,9,9,9,9,10,10)}[q]
    return [(a,s,r-a-s) for r in range(9,18) for a in range(cut[r-9],r-1)
            for s in range(1,(r-a)//2+1)]

def at(T,n,m):
    v=[0]*len(next(iter(T.values())))
    for (i,j),g in T.items(): add(v,g,comb(n,i)*comb(m,j))
    return v

def anchor(g):
    t=sp.Symbol("t")
    f=sp.Poly.from_list(g[::-1],t,domain=sp.ZZ).sqf_part()
    seq=[f,f.diff()]
    while seq[-1].degree()>0:
        b=seq[-1]
        rem=-seq[-2].prem(b if b.LC()>0 else -b)
        seq.append(rem.primitive()[1])
    def changes(v):
        v=[bool(x>0) for x in v if x]
        return sum(a!=b for a,b in zip(v,v[1:]))
    return f.degree(),tuple(changes(v) for v in (
        [p.LC()*(-1)**p.degree() for p in seq],[p.TC() for p in seq],[p.LC() for p in seq]))

cpp=r'''
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
using Z=mpz_class;
using V=vector<Z>;
using M=vector<V>;
Z choose(int n,int k){ Z z; mpz_bin_uiui(z.get_mpz_t(),n,k); return z; }
void quotient(Z& v,const Z& b){
    mpz_divexact(v.get_mpz_t(),v.get_mpz_t(),b.get_mpz_t());
}
Z resultant_slow(const V& f,const V& g){
    int d=f.size()-1, n=2*d-1; M a(n,V(n));
    for(int i=0;i<d-1;i++) for(int j=0;j<=d;j++) a[i][i+j]=f[d-j];
    for(int i=0;i<d;i++) for(int j=0;j<d;j++) a[d-1+i][i+j]=g[d-1-j];
    Z prev=1; int sign=1;
    for(int k=0;k<n-1;k++){
        if(a[k][k]==0){
            int p=k+1; while(p<n && a[p][k]==0) p++;
            if(p==n) return 0;
            swap(a[k],a[p]); sign=-sign;
        }
        for(int i=k+1;i<n;i++) for(int j=k+1;j<n;j++){
            a[i][j]=a[k][k]*a[i][j]-a[i][k]*a[k][j];
            quotient(a[i][j],prev);
        }
        prev=a[k][k];
    }
    return sign*a.back().back();
}
Z disc(const V& f){
    int d=f.size()-1; assert(f[d]!=0);
    V a=f,b(d),der(d);
    for(int i=0;i<d;i++) der[i]=b[i]=(i+1)*f[i+1];
    Z den=1, res;
    for(int m=d-1;m>=1;m--){
        Z v=b[m]*b[m], w=a[m+1]*b[m], c=b[m]*a[m]-a[m+1]*b[m-1];
        V rem(m);
        for(int i=0;i<m;i++){
            rem[i]=v*a[i]-c*b[i];
            if(i) rem[i]-=w*b[i-1];
            if(den!=1) quotient(rem[i],den);
        }
        if(rem.back()==0){res=resultant_slow(f,der); break;}
        if(m==1){res=rem[0]; break;}
        den=v; a.swap(b); b.swap(rem);
    }
    quotient(res,f[d]);
    if((d*(d-1)/2)%2) res=-res;
    return res;
}
void differences(V& a){
    for(int i=1;i<(int)a.size();i++)
        for(int j=a.size()-1;j>=i;j--) a[j]-=a[j-1];
}
V scales(int n){
    V s(n+1); s[n]=1;
    for(int j=n;j>0;j--) s[j-1]=j*s[j];
    return s;
}
V ordinary(const V& a,const V& scale){
    int n=a.size()-1; V p(n+1); p[0]=a[n]*scale[n];
    for(int j=n-1;j>=0;j--){
        for(int i=n-j;i>=1;i--){
            mpz_mul_ui(p[i].get_mpz_t(),p[i].get_mpz_t(),j);
            mpz_sub(p[i].get_mpz_t(),p[i-1].get_mpz_t(),p[i].get_mpz_t());
        }
        p[0]=a[j]*scale[j]-j*p[0];
    }
    return p;
}
Z eval(const M& p,int x,int y){
    Z v=0;
    for(auto i=p.rbegin();i!=p.rend();i++){
        Z z=0; for(auto j=i->rbegin();j!=i->rend();j++) z=z*y+*j;
        v=v*x+z;
    }
    return v;
}
struct Row{int i,j; V g;};
struct Stats{int degree=-1, nonzero=0,negative=0,positive_origin=0;};
Stats stats(const M& p){
    Stats s; s.positive_origin=p[0][0]>0;
    for(int i=0;i<(int)p.size();i++) for(int j=0;j<(int)p[i].size();j++) if(p[i][j]!=0){
        s.nonzero++; s.negative+=p[i][j]<0; s.degree=max(s.degree,i+j);
    }
    return s;
}
M wedge(const M& p,int D,bool swap){
    M a(D+1); for(int i=0;i<=D;i++) a[i].resize(D-i+1);
    for(int i=0;i<(int)p.size();i++) for(int j=0;j<(int)p[i].size();j++) if(p[i][j]!=0){
        int n=swap?j:i;
        for(int k=0;k<=n;k++) a[k][i+j-k]+=choose(n,k)*p[i][j];
    }
    return a;
}
int main(){
    int N,M0,I,J,K,d,nrow;
    if(!(cin>>N>>M0>>I>>J>>K>>d>>nrow)) return 1;
    vector<Row> rows(nrow);
    for(auto& row:rows){cin>>row.i>>row.j; row.g.resize(d+1); for(Z& v:row.g) cin>>v;}
    M C(I+1,V(I+1)); for(int p=0;p<=I;p++) for(int i=0;i<=p;i++) C[p][i]=choose(N,p-i);
    for(int fn=0;fn<3;fn++){
        int mult=fn==2 ? 2*d-2 : 1, A=I*mult,B=J*mult,D=K*mult;
        V scx=scales(A),scy=scales(B); M p(A+1);
        for(int i=0;i<=A;i++) p[i].resize(min(B,D-i)+1);
        for(int y=0;y<=B;y++){
            V cy(J+1); for(int j=0;j<=J;j++) cy[j]=choose(M0+y,j);
            M U(I+1,V(d+1)), dx=U;
            for(auto& row:rows) for(int k=0;k<=d;k++)
                U[row.i][k]+=cy[row.j]*row.g[k];
            for(int j=0;j<=I;j++) for(int i=0;i<=j;i++) if(C[j][i]!=0)
                for(int k=0;k<=d;k++) dx[i][k]+=C[j][i]*U[j][k];
            V a(min(A,D-y)+1);
            for(Z& z:a){
                z=fn==2 ? disc(dx[0]) : dx[0][fn==1?d:0];
                for(int i=0;i<I;i++) for(int k=0;k<=d;k++) dx[i][k]+=dx[i+1][k];
            }
            differences(a);
            for(int i=0;i<(int)a.size();i++) p[i][y].swap(a[i]);
        }
        for(auto& v:p){differences(v); v=ordinary(v,scy);}
        for(int j=0;j<=B;j++){
            V v(min(A,D-j)+1);
            for(int i=0;i<(int)v.size();i++) p[i][j].swap(v[i]);
            v=ordinary(v,scx);
            for(int i=0;i<(int)v.size();i++) p[i][j].swap(v[i]);
        }
        Z val1,val2; cin>>val1>>val2;
        if(!cin || eval(p,A+3,2)!=val1*scx[0]*scy[0] ||
                   eval(p,4,B+1)!=val2*scx[0]*scy[0]) throw runtime_error("external-node check");
        Stats z=stats(p); int mask=0;
        if(z.negative || !z.positive_origin) for(int b:{0,1}){
            auto s=stats(wedge(p,D,b));
            if(s.negative || !s.positive_origin) mask|=1<<b;
        }
        cout<<z.degree<<" "<<z.nonzero<<" "<<z.negative<<" "<<z.positive_origin<<" "<<mask<<"\n";
    }
}
'''

clock=time.monotonic()
with tempfile.TemporaryDirectory(prefix="chow_cont_",dir=".") as ws:
    p=Path(ws).resolve()
    (p/"disc.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"disc.cpp"),"-lgmpxx","-lgmp","-o",str(p/"disc")],check=True)
    for q in (5,7,9):
        counts=Counter(); last=0; uncert=[]
        for a,s,h in misses(q):
            T=table(q,a,s,h); N=s+8; M=h+8; d=(a+s+h-1)//2
            I=max(i for i,j in T); J=max(j for i,j in T); K=max(i+j for i,j in T)
            assert anchor(at(T,N,M))==(d,(d,0,0))
            words=[N,M,I,J,K,d,len(T)]
            for (i,j),g in T.items(): words.extend((i,j,*g))
            for f,mul in enumerate((1,1,2*d-2)):
                for x,y in ((mul*I+3,2),(4,mul*J+1)):
                    g=at(T,N+x,M+y)
                    words.append(g[0] if f==0 else g[-1] if f==1 else int(dup_discriminant(g[::-1],sp.ZZ)))
            raw=subprocess.run([str(p/"disc")],input=" ".join(map(str,words)),text=True,capture_output=True,check=True)
            out=[list(map(int,l.split())) for l in raw.stdout.splitlines()]
            assert len(out)==3
            counts["anchors"]+=1
            counts["original quadrant"]+=all(z[2]==0 and z[3] for z in out)
            counts["both wedges"]+=all(z[4]==0 for z in out)
            counts["nonzero disc coefficients"]+=out[2][1]
            if any(z[4] for z in out):
                uncert.append((a,s,h,out))
                print("inconclusive",q,uncert[-1],flush=True)
            if counts["anchors"]%10==0 or (a,s,h)==(15,1,1):
                print("q",q,"through",(a,s,h),dict(counts),"elapsed",round(time.monotonic()-clock,1),flush=True)
            if time.monotonic()-clock>275: break
        print("field end",q,"completed",counts["anchors"],"of",len(misses(q)),"uncertified",uncert,flush=True)
        for f in (prod,step,single,low): f.cache_clear()
        if time.monotonic()-clock>275: break
```
