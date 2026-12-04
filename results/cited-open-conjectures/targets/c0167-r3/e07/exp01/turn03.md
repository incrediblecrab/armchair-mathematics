```python
from collections import Counter
from fractions import Fraction
from math import comb, factorial, isqrt
from pathlib import Path
import subprocess, tempfile

# No external C++ headers. Use leading characteristic polynomials, whose
# signs at a nonintegral rational give exact inertia by Jacobi's criterion.
source = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using I=__int128;
using Rows=array<int,10>;
struct Part { array<int,10> c{}; int n=0; };
int pc(int x){return __builtin_popcount(unsigned(x));}
int fst(int x){return __builtin_ctz(unsigned(x));}
Part refine(const Rows& a,Part p){
    for(;;){
        Part s;
        for(int i=0;i<p.n;++i){
            int c=p.c[i];
            if(!(c&(c-1))){s.c[s.n++]=c;continue;}
            array<pair<U,int>,10> z;int k=0;
            for(int w=c;w;w&=w-1){
                int v=fst(w);U sig=0;
                for(int h=0;h<p.n;++h)sig=(sig<<4)+pc(a[v]&p.c[h]);
                z[k++]={sig,1<<v};
            }
            sort(z.begin(),z.begin()+k);
            for(int h=0;h<k;++h){
                if(!h||z[h].first!=z[h-1].first)s.c[s.n++]=0;
                s.c[s.n-1]|=z[h].second;
            }
        }
        if(s.n==p.n)return s;
        p=s;
    }
}
U canon(const Rows& a,Part p,int n){
    if(p.n==n){
        U code=0;int k=0;
        for(int j=1;j<n;++j)for(int i=0;i<j;++i,++k)
            if(a[fst(p.c[j])]&p.c[i])code|=U(1)<<k;
        return code;
    }
    int g=-1;
    for(int i=0;i<p.n;++i)
        if(pc(p.c[i])>1&&(g<0||pc(p.c[i])<pc(p.c[g])))g=i;
    int tried=0;U best=~U(0);
    for(int w=p.c[g];w;w&=w-1){
        int v=fst(w),bit=1<<v;bool twin=false;
        for(int h=tried;h;h&=h-1){
            int u=fst(h);
            if(!((a[v]^a[u])&~(bit|(1<<u)))){twin=true;break;}
        }
        if(twin)continue;
        tried|=bit;Part q;
        for(int i=0;i<p.n;++i){
            if(i==g){q.c[q.n++]=bit;q.c[q.n++]=p.c[i]^bit;}
            else q.c[q.n++]=p.c[i];
        }
        best=min(best,canon(a,refine(a,q),n));
    }
    return best;
}
Rows decode(U code,int n){
    Rows a{};int k=0;
    for(int j=1;j<n;++j)for(int i=0;i<j;++i,++k)
        if((code>>k)&1){a[i]|=1<<j;a[j]|=1<<i;}
    return a;
}
bool connected(const Rows& a,int n){
    int seen=1,work=1;
    while(work){int v=fst(work);work&=work-1;int more=a[v]&~seen;seen|=more;work|=more;}
    return seen==(1<<n)-1;
}
int above(const Rows& a,int n,int q){
    constexpr int S=256;
    if(q%S==0)abort();
    long long p[11]={1};int neg=0;bool prev=false;
    for(int k=0;k<n;++k){
        // Border B by incidence vector v.  From
        // p_new(x)=p(x)*(x-v^T(xI-B)^(-1)v), the coefficients
        // are obtained by convolving those of p with v^T B^i v.
        int mask=(1<<k)-1,v=a[k]&mask;
        long long moments[10]{},w[10]{};
        for(int h=v;h;h&=h-1)w[fst(h)]=1;
        for(int i=0;i<k;++i){
            for(int h=v;h;h&=h-1)moments[i]+=w[fst(h)];
            if(i+1==k)break;
            long long z[10]{};
            for(int j=0;j<k;++j)for(int h=a[j]&mask;h;h&=h-1)z[j]+=w[fst(h)];
            copy(z,z+k,w);
        }
        for(int j=k+1;j>=2;--j)
            for(int h=0;h<=j-2;++h)p[j]-=p[h]*moments[j-2-h];
        I val=1;
        for(int j=1;j<=k+1;++j)
            val=val*q+I(p[j])*(I(1)<<(8*j));
        if(!val)abort();
        bool sign=(val<0);neg+=sign!=prev;prev=sign;
    }
    return neg;
}
// Bound for each Horner intermediate: |q|<=5S, |lambda_i|<=9, so
// its absolute value is <=(14S)^10<2^119, including partial prefixes
// (use the binomial coefficient bound on each coefficient).
// In the bordering convolution, |p[h]|<=C(k,h)*9^h and
// |v^T B^i v|<=k*9^i. For every j<=10 the 64-bit bound is ample.
int main(){
    constexpr int S=256;
    int lo[82]{},hi[82]{};
    for(int d=1;d<=81;++d){
        while(d*(lo[d]+1)*(lo[d]+1)<=S*S)++lo[d];
        hi[d]=lo[d]+(d*lo[d]*lo[d]!=S*S);
    }
    unordered_set<U> prev{0};
    for(int n=2;n<=10;++n){
        unordered_set<U> curr;
        vector<int> masks[11];
        for(int x=0;x<(1<<(n-1));++x)masks[pc(x)].push_back(x);
        for(U code:prev){
            Rows a=decode(code,n-1);int m=__builtin_popcountll(code),b=1<<(n-1);
            int mind=10;for(int i=0;i<n-1;++i)mind=min(mind,pc(a[i]));
            for(int k=0;k<=min({n-1,16-m,mind+1});++k){
                if(n*k>2*(m+k))continue;
                int req=0;for(int i=0;i<n-1;++i)if(pc(a[i])<k)req|=1<<i;
                for(int x:masks[k]){
                    if((x&req)!=req)continue;
                    Rows t=a;t[n-1]=x;
                    for(int h=x;h;h&=h-1)t[fst(h)]|=b;
                    Part p;p.c[p.n++]=(1<<n)-1;p=refine(t,p);
                    // The first refined cell lies in the minimum-degree cell.
                    // Deleting any one of its vertices supplies an allowed parent.
                    if(p.c[0]&b)curr.insert(canon(t,p,n));
                }
            }
        }
        long long all[17]{},conn[17]{},pass=0,other=0;int hist[11]{};
        for(U code:curr){
            int m=__builtin_popcountll(code);++all[m];
            Rows a=decode(code,n);if(!connected(a,n))continue;
            ++conn[m];int deg[10];for(int i=0;i<n;++i)deg[i]=pc(a[i]);
            int l=0,r=0;
            for(int j=1;j<n;++j)for(int h=a[j]&((1<<j)-1);h;h&=h-1){
                int d=deg[j]*deg[fst(h)];l+=lo[d];r+=hi[d];
            }
            if(l%S==0)--l;
            if(r%S==0)++r;
            int k=above(a,n,l-S);++hist[k];
            if(k<=1){++pass;continue;}
            ++other;
            cout<<"X "<<n<<" "<<code<<" "<<l<<" "<<r<<" "<<k<<" "<<above(a,n,r-S)<<"\n";
        }
        cout<<"N "<<n;
        for(auto v:all)cout<<" "<<v;
        for(auto v:conn)cout<<" "<<v;
        cout<<" "<<pass<<" "<<other<<" "<<hist[0]<<" "<<hist[1]<<endl;
        prev.swap(curr);
    }
}
'''

def partitions(n, least=1):
    if not n:
        yield ()
    for i in range(least, n+1):
        for rest in partitions(n-i, i):
            yield (i,)+rest

def burnside(n):
    total = [Fraction(0)]*17
    for parts in partitions(n):
        perm = []
        for k in parts:
            b = len(perm)
            perm.extend(b+(j+1)%k for j in range(k))
        unseen = {(i,j) for j in range(n) for i in range(j)}
        f = [1]+[0]*16
        while unseen:
            e = next(iter(unseen))
            k = 0
            while e in unseen:
                unseen.remove(e)
                e = tuple(sorted((perm[e[0]],perm[e[1]])))
                k += 1
            for j in range(16,k-1,-1):
                f[j] += f[j-k]
        z = 1
        for k,v in Counter(parts).items():
            z *= k**v * factorial(v)
        for j in range(17):
            total[j] += Fraction(f[j], z)
    assert all(x.denominator==1 for x in total)
    return list(map(int,total))

A = [burnside(n) for n in range(11)]
partial = [[0]*17 for _ in range(11)]
partial[0][0] = 1
C = [[0]*17]
for n in range(1,11):
    C.append([a-b for a,b in zip(A[n],partial[n])])
    for m,c in enumerate(C[n]):
        assert c >= 0
        if not c: continue
        for v in range(10,n-1,-1):
            for e in range(17):
                for k in range(1,v//n+1):
                    if k*m>e: break
                    partial[v][e] += partial[v-k*n][e-k*m]*comb(c+k-1,k)
    assert partial[n]==A[n]

def refine_exception(n,code):
    import sympy as sp
    x=sp.symbols('x')
    M=sp.zeros(n)
    edges=[]
    for j in range(n):
        for i in range(j):
            if code >> (j*(j-1)//2+i) & 1:
                edges.append((i,j))
                M[i,j]=M[j,i]=1
    ds=[int(sum(M.row(i))) for i in range(n)]
    products=[ds[i]*ds[j] for i,j in edges]
    p=M.charpoly(x).as_poly()
    # With all roots real, Descartes counts positive roots exactly, with multiplicity.
    def above(q):
        signs=[sp.sign(c) for c in sp.Poly(p.as_expr().subs(x,x+q),x).all_coeffs() if c]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    for bits in (16,32,64):
        S=1<<bits
        lows=[isqrt(S*S//k) for k in products]
        l=sum(lows); r=l+sum(z*z*k!=S*S for k,z in zip(products,lows))
        if above(sp.Rational(l-S,S))<=1:return "refined pass",bits
        if above(sp.Rational(r-S,S))>=2:return "violation",(edges,l,r,S,p.as_expr())
    R=sum(1/sp.sqrt(k) for k in products)
    t=p.real_roots()[-2]
    h=sp.polys.numberfields.to_number_field(R-t-1).to_root()
    if h.is_nonnegative:return "algebraic pass",str(h)
    return ("violation" if h.is_negative else "unresolved"),(edges,R,t)

with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"check.cpp").write_text(source)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"check.cpp"),"-o",str(p/"check")],check=True)
    proc=subprocess.Popen([str(p/"check")],stdout=subprocess.PIPE,text=True)
    levels=[]; exceptions=[]
    for line in proc.stdout:
        tag,*z=line.split()
        z=list(map(int,z))
        if tag=="X":
            exceptions.append(z)
            continue
        assert tag=="N"
        n=z[0]; all_counts=z[1:18]; connected_counts=z[18:35]
        passed,other,zero,one=z[35:]
        assert all_counts==A[n] and connected_counts==C[n]
        assert passed+other==sum(C[n]) and passed==zero+one
        levels.append(n)
        print("n",n,"independent Burnside and connected counts match; m=n-1..16:",
              connected_counts[n-1:],"inertia 0,1,needs refinement:",zero,one,other,flush=True)
    assert proc.wait()==0 and levels==list(range(2,11))
    for n,code,*coarse in exceptions:
        print("refinement",n,code,coarse,refine_exception(n,code))
print("Independent finite enumeration total:",sum(sum(C[n]) for n in range(2,11)))
```
