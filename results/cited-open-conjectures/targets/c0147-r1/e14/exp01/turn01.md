```python
from functools import cache
from math import factorial, prod
from collections import Counter
import os, shutil, subprocess, tempfile
from pathlib import Path

n, K = 13, 79

def partitions(s, cap):
    if not s:
        yield ()
    for a in range(min(s, cap), 0, -1):
        for rest in partitions(s-a, a):
            yield (a,) + rest

parts = sorted(partitions(n, n))
assert len(parts) == 101

@cache
def chi(lam, rho):
    if not rho:
        return int(not lam)
    r, h = rho[0], len(lam)
    beta = tuple(v+h-1-i for i, v in enumerate(lam))
    ans = 0
    for i, b in enumerate(beta):
        c = b-r
        if c < 0 or c in beta:
            continue
        moved = sorted(beta[:i]+(c,)+beta[i+1:], reverse=True)
        nu = tuple(v-h+1+j for j, v in enumerate(moved) if v-h+1+j)
        ans += (-1)**sum(c < v < b for v in beta) * chi(nu, rho[1:])
    return ans

z = [prod(r**m * factorial(m) for r, m in Counter(p).items()) for p in parts]
X = [[chi(p, r) for r in parts] for p in parts]
cols = list(zip(*X))
assert all(sum(a*b for a,b in zip(u,v)) == (z[i] if i == j else 0)
           for i,u in enumerate(cols) for j,v in enumerate(cols[:i+1]))
bound2 = 4**n * factorial(n)
assert bound2 < 998244353 * 469762049
data = [str(bound2)]
for p, zp in zip(parts, z):
    data.append(" ".join(map(str, (len(p), *p, zp))))
data += [" ".join(map(str, row)) for row in X]
print("Character table checked; signed reconstruction bound:", bound2, flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using u32=uint32_t; using u64=uint64_t; using i64=int64_t;
using I=__int128_t; using U=__uint128_t;
constexpr int S=101,n=13,K=79;
constexpr u32 p1=998244353,p2=469762049;
struct Shape {
    array<int,n> row{};
    int A=0,B=0,L=1;
    i64 z;
    vector<int> lower,hooks;
    vector<vector<i64>> num;
} s[S];
int X[S][S], Lmax=1;
i64 bound2;
void require(bool ok,const char* msg){if(!ok) throw runtime_error(msg);}
template<u32 p> u32 norm(i64 x){i64 r=x%i64(p);return r<0?r+p:r;}
template<u32 p> u32 mul(u32 a,u32 b){return u64(a)*b%p;}
template<u32 p> u32 pw(u32 a,u32 e){
    u32 v=1;
    for(;e;e>>=1,a=mul<p>(a,a)) if(e&1) v=mul<p>(v,a);
    return v;
}
template<u32 p> void inverse_ntt(u32* a,int l){
    for(int i=1,j=0;i<l;i++){
        int b=l>>1; for(;j&b;b>>=1) j^=b; j^=b;
        if(i<j) swap(a[i],a[j]);
    }
    for(int h=1;h<l;h*=2){
        u32 root=pw<p>(3,p-1-(p-1)/(2*h));
        for(int i=0;i<l;i+=2*h){
            u32 w=1;
            for(int j=0;j<h;j++,w=mul<p>(w,root)){
                u32 u=a[i+j],v=mul<p>(w,a[i+j+h]);
                a[i+j]=u+v>=p?u+v-p:u+v;
                a[i+j+h]=u>=v?u-v:u+p-v;
            }
        }
    }
    u32 scale=pw<p>(l,p-2), ig=pw<p>(3,p-2);
    for(int d=0;d<l;d++,scale=mul<p>(scale,ig)) a[d]=mul<p>(scale,a[d]);
}
template<u32 p> void recover(){
    vector<u32> samples[S];
    u32 iz[S], invnorm[S], P[S][S]={};
    for(int i=0;i<S;i++){
        iz[i]=pw<p>(s[i].z%p,p-2);
        samples[i].resize(s[i].lower.size()*s[i].L);
    }
    u32 omega=pw<p>(3,(p-1)/Lmax),q=3;
    require(pw<p>(omega,Lmax/2)==p-1,"NTT root order");
    for(int g=0;g<Lmax;g++,q=mul<p>(q,omega)){
        u32 qp[K*n+n+1], ratio[n+1], w[S];
        qp[0]=1;
        for(int d=1;d<=K*n+n;d++) qp[d]=mul<p>(qp[d-1],q);
        for(int r=1;r<=n;r++){
            require(qp[K*r]!=1,"singular scalar product");
            ratio[r]=mul<p>(p+1-qp[r],pw<p>(p+1-qp[K*r],p-2));
        }
        for(int r=0;r<S;r++){
            w[r]=iz[r];
            for(int a:s[r].row) if(a) w[r]=mul<p>(w[r],ratio[a]);
        }
        int last=S-1;
        while(g%(Lmax/s[last].L)) --last;
        for(int i=0;i<=last;i++){
            // G[h]=<s_i,s_h> from (2.1), using s_i=sum chi_i(rho)*p_rho/z_rho.
            u32 cx[S],G[S];
            for(int r=0;r<S;r++) cx[r]=norm<p>(i64(w[r])*X[i][r]);
            for(int h:s[i].lower){
                i64 acc=0;
                for(int r=0;r<S;r++) acc+=i64(cx[r])*X[h][r];
                G[h]=norm<p>(acc);
            }
            // Schur and monomial unitriangularity give the same monic P_i.
            U projected[S]={};
            for(int j:s[i].lower){
                if(j==i) break;
                U dot=0;
                for(int h:s[j].lower) dot+=u64(G[h])*P[j][h];
                u32 c=mul<p>(u32(dot%p),invnorm[j]);
                for(int h:s[j].lower) projected[h]+=u64(c)*P[j][h];
            }
            U dot=0;
            for(int h:s[i].lower){
                P[i][h]=(h==i?1:(p-u32(projected[h]%p))%p);
                dot+=u64(G[h])*P[i][h];
            }
            u32 sq=dot%p;
            require(sq!=0,"singular Gram pivot");
            invnorm[i]=pw<p>(sq,p-2);
            int stride=Lmax/s[i].L;
            if(g%stride==0){
                u32 hook=1;
                for(int e:s[i].hooks) hook=mul<p>(hook,p+1-qp[e]);
                int j=0;
                for(int h:s[i].lower)
                    samples[i][(j++)*s[i].L+g/stride]=mul<p>(hook,P[i][h]);
            }
        }
    }
    const u32 crt=pw<p2>(p1%p2,p2-2);
    for(int i=0;i<S;i++){
        auto &v=s[i];
        for(size_t h=0;h<v.lower.size();h++){
            u32 *a=samples[i].data()+h*v.L;
            inverse_ntt<p>(a,v.L);
            for(int d=0;d<v.L;d++){
                int x=d%K,y=d/K;
                if(x>v.A || y>v.B){require(!a[d],"bidegree support");continue;}
                auto &c=v.num[h][y*(v.A+1)+x];
                if(p==p1) c=a[d];
                else {
                    i64 b=mul<p2>(norm<p2>(i64(a[d])-c),crt);
                    c+=i64(p1)*b;
                    const i64 M=i64(p1)*p2;
                    if(c>M/2) c-=M;
                    require(2*abs(c)<=bound2,"signed lift bound");
                }
            }
        }
    }
    cout<<"Recovered modulus "<<p<<endl;
}
I add(I a,I b){I c;require(!__builtin_add_overflow(a,b,&c),"prefix overflow");return c;}
I sub(I a,I b){I c;require(!__builtin_sub_overflow(a,b,&c),"difference overflow");return c;}
string dec(I x){
    if(x<0) return "-"+dec(-x);
    string a; do{a+=char('0'+x%10);x/=10;}while(x);
    reverse(a.begin(),a.end());return a;
}
vector<I> coefficients(const Shape& s,const vector<i64>& f,int k,int top){
    vector<I> a(top+1);
    for(int j=0;j<=s.B && j*k<=top;j++)
        for(int x=0;x<=s.A && x+j*k<=top;x++)
            a[x+j*k]=add(a[x+j*k],f[j*(s.A+1)+x]);
    for(int z=0;z<n;z++)
        for(int d=1;d<=top;d++) a[d]=add(a[d],a[d-1]);
    return a;
}
u64 cnt[3][3]={};
void tally(int region,I v,int i,int h,int m,int r,int a,int b){
    int sign=(v>0)-(v<0);
    if(sign<0 && !cnt[region][0])
        cout<<"First negative, region/mu-index/lambda-index/m/r/a/b/value: "
            <<region<<" "<<i<<" "<<h<<" "<<m<<" "<<r<<" "<<a<<" "<<b<<" "<<dec(v)<<endl;
    cnt[region][sign+1]++;
}
int main(){
    cin>>bound2;
    int pairs=0;
    for(int i=0;i<S;i++){
        auto &v=s[i];
        int len;cin>>len;
        for(int j=0;j<len;j++) cin>>v.row[j];
        cin>>v.z;
        for(int a=0;a<len;a++) for(int b=0;b<v.row[a];b++){
            int arm=v.row[a]-1-b,leg1=1;
            for(int r=a+1;r<len;r++) leg1+=v.row[r]>b;
            v.hooks.push_back(arm+K*leg1);
            v.A+=arm;v.B+=leg1;
        }
        while(v.L<=v.A+K*v.B) v.L*=2;
        Lmax=max(Lmax,v.L);
        for(int h=0;h<=i;h++){
            bool dom=true;int d=0;
            for(int r=0;r<n;r++){
                d+=v.row[r]-s[h].row[r];
                if(d<0) dom=false;
            }
            if(dom) v.lower.push_back(h);
        }
        pairs+=v.lower.size();
        v.num.resize(v.lower.size(),vector<i64>((v.A+1)*(v.B+1)));
    }
    for(auto &row:X) for(int &x:row) cin>>x;
    require(bool(cin),"input");
    cout<<"Dominated pairs "<<pairs<<"; dominance zeros "<<S*S-pairs<<endl;
    recover<p1>();recover<p2>();
    u64 nnz=0; i64 largest=0;
    const array<int,n> exmu={4,3,3,2,1},exlam={3,3,3,2,2};
    for(int i=0;i<S;i++){
        auto &v=s[i];
        vector<i64> diag(v.num.back().size());diag[0]=1;
        for(int e:v.hooks){
            int a=e%K,b=e/K;
            for(int j=v.B;j>=b;j--) for(int x=v.A;x>=a;x--)
                diag[j*(v.A+1)+x]-=diag[(j-b)*(v.A+1)+x-a];
        }
        require(v.num.back()==diag,"diagonal hook product");
        for(size_t h=0;h<v.lower.size();h++){
            int t=v.lower[h];
            const auto &f=v.num[h];
            for(size_t z=0;z<f.size();z++){
                require(f[z]==-f[f.size()-1-z],"numerator inversion");
                nnz+=(f[z]!=0);largest=max(largest,abs(f[z]));
            }
            for(int k=1;k<=v.A;k++){
                int top=(v.A+k*v.B-n)/2;
                auto c=coefficients(v,f,k,top);
                for(int d=0;d<=top;d++) tally(0,c[d],i,t,d,k,0,0);
                if(k==2 && v.row==exmu && s[t].row==exlam)
                    cout<<"Interior check (4,3,3,2,1)/(3,3,3,2,2), k=2,d=20: "
                        <<dec(c.at(20))<<endl;
            }
            array<vector<I>,n> tab;
            for(int u=0;u<n;u++){
                int k=v.A+1+u;
                tab[u]=coefficients(v,f,k,(v.B+1)*k-1);
            }
            for(int m=0;m<=v.B;m++){
                for(int r=0;r<v.A;r++){
                    I w[n];
                    for(int u=0;u<n;u++) w[u]=tab[u][m*(v.A+1+u)+r];
                    for(int a=0;a<n;a++){
                        tally(1,w[0],i,t,m,r,a,0);
                        for(int j=0;j<n-1-a;j++) w[j]=sub(w[j+1],w[j]);
                    }
                }
                I mixed[n][n];
                for(int x=0;x<n;x++){
                    I w[n];
                    for(int y=0;y<n-x;y++)
                        w[y]=tab[x+y][m*(v.A+1+x+y)+v.A+x];
                    for(int b=0;b<n-x;b++){
                        mixed[b][x]=w[0];
                        for(int j=0;j<n-1-x-b;j++) w[j]=sub(w[j+1],w[j]);
                    }
                }
                for(int b=0;b<n;b++) for(int a=0;a<n-b;a++){
                    tally(2,mixed[b][0],i,t,m,v.A,a,b);
                    for(int j=0;j<n-1-a-b;j++)
                        mixed[b][j]=sub(mixed[b][j+1],mixed[b][j]);
                }
            }
        }
    }
    cout<<"Nonzero bidegrees "<<nnz<<"; largest absolute coefficient "<<largest<<endl;
    const char* name[]={"direct","fixed remainder differences","variable remainder differences"};
    for(int j=0;j<3;j++)
        cout<<name[j]<<" (negative,zero,positive): "
            <<cnt[j][0]<<" "<<cnt[j][1]<<" "<<cnt[j][2]<<endl;
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("Native compiler unavailable; reconstruction not run.")
else:
    with tempfile.TemporaryDirectory() as td:
        cpp, exe = Path(td)/"test.cpp", Path(td)/"test"
        cpp.write_text(src)
        subprocess.run([compiler, "-O3", "-std=c++17", str(cpp), "-o", str(exe)], check=True)
        env = dict(os.environ, LC_ALL="C")
        result = subprocess.run([str(exe)], input="\n".join(data)+"\n", text=True,
                                capture_output=True, env=env)
        print(result.stdout, end="")
        if result.returncode:
            print("Computation incomplete:", result.returncode, result.stderr)
```
