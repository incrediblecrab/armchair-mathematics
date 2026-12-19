```python
from collections import defaultdict
from math import factorial
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil
import subprocess

start = monotonic()
targets = (21, 22, 23)
M = max(targets)
shapes, A = {(): 1}, [[1]]
for m in range(1, M+1):
    nxt = defaultdict(int)
    for p, f in shapes.items():
        for i, v in enumerate(p):
            if i == 0 or p[i-1] > v:
                nxt[p[:i] + (v+1,) + p[i+1:]] += f
        nxt[p+(1,)] += f
    row = [0]*(m+1)
    for p, f in nxt.items():
        row[p[0]] += f*f
    assert sum(row) == factorial(m)
    A.append(row)
    shapes = nxt

intervals, caps = [], defaultdict(int)
for m in targets:
    spans = defaultdict(list)
    for j in range(2, m):
        S, T, C = A[m-1][j], A[m-1][j-1], A[m][j]
        assert (m-j)*C <= m*m*S
        K = (C-T-1)//S
        for k in range(max(1,7-j), K+1):
            d = j+k
            lo, hi = max(193,k,m,d+49-m), max(K,k-1+(C-k*S-1)//T)
            if lo <= hi:
                spans[d].append((lo,hi))
    count = last = 0
    for d, z in sorted(spans.items()):
        u = []
        for lo,hi in sorted(z):
            if u and lo <= u[-1][1]+1:
                u[-1] = (u[-1][0],max(hi,u[-1][1]))
            else:
                u.append((lo,hi))
        for lo,hi in u:
            intervals.append((m,d,lo,hi))
            count += hi-lo+1
            last = max(last,hi)
            for k in range(1,d):
                caps[k] = max(caps[k],hi+1)
    print("target, exact residual count, last n:",m,count,last,flush=True)

# Factor the centrosymmetric Gessel matrix into its restrictions to the
# symmetric and antisymmetric subspaces. This speeds up the formal determinants.
def add(p,q,sign=1):
    t = defaultdict(int,p)
    for u,c in q.items():
        t[u] += sign*c
    return {u:c for u,c in t.items() if c}

def mul(p,q):
    t = defaultdict(int)
    for (a,b),c in p.items():
        for (i,j),v in q.items():
            t[a+i,b+j] += c*v
    return {u:c for u,c in t.items() if c}

def det(mat):
    dp = {0:{(0,0):1}}
    for row in mat:
        nxt = {}
        for mask,p in dp.items():
            for j,q in enumerate(row):
                bit = 1<<j
                if not mask & bit:
                    dest = mask|bit
                    sg = (-1)**((mask>>(j+1)).bit_count()%2)
                    nxt[dest] = add(nxt.get(dest,{}),mul(p,q),sg)
        dp = nxt
    return dp[(1<<len(mat))-1]

def terms(k):
    R = [{(0,0):1},{(0,1):1}]
    for r in range(1,k-1):
        R.append(add(R[-2],{(s+1,l):r*c for (s,l),c in R[-1].items()},-1))
    h = k//2
    mats = []
    for sign in (-1,1):
        size = h + int(sign == 1 and k%2)
        mat = []
        for i in range(size):
            row = [add(R[abs(i-j)],R[abs(i-(k-1-j))],sign) for j in range(h)]
            if size > h:
                row.append(R[abs(i-h)])
            mat.append(row)
        mats.append(mat)
    z = mul(det(mats[0]),det(mats[1]))
    assert all((s-l)%2 == 0 for s,l in z)
    return [((s-l)//2,l,c) for (s,l),c in z.items()]

width = max(caps)
data = [f"{M} {width} {len(intervals)}"]
data.extend(" ".join(map(str,row)) for row in A)
data.extend(" ".join(map(str,v)) for v in intervals)
for k in range(1,width+1):
    ts = terms(k) if k >= 3 else []
    data.append(f"{caps[k]} {len(ts)}")
    data.extend(" ".join(map(str,t)) for t in ts)

src = r'''
#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <gmpxx.h>
using namespace std;
using Z=mpz_class;
using Clock=chrono::steady_clock;
struct Term {int t,l; Z c;};
struct Column {
    int k,cap,lo=0,hi=0,ql=0,qh=0,i=-1,w;
    vector<Term> ts;
    vector<vector<Z>> ring;
    vector<Z> f,g;
    Z cat=1, tmp, den, num;
    void read(int width) {
        k=width;
        int n; cin>>cap>>n;
        for(int a=0;a<n;a++) {
            Term e; cin>>e.t>>e.l>>e.c;
            ts.push_back(e);
            lo=min(lo,e.t); hi=max(hi,e.t);
            ql=min(ql,e.t+e.l); qh=max(qh,e.t+e.l);
        }
        w=max(2,hi-lo+1);
        ring.assign(w,vector<Z>(k+1)); f.resize(hi-lo+1); g.resize(qh-ql+1);
    }
    void factors(vector<Z>&v,int n,int a,int b) {
        v.back()=1;
        for(int j=b-1;j>=a;j--) v[j-a]=v[j+1-a]*(n+j+1);
    }
    void get(int n,Z&u) {
        if(k==1) {u=1;return;}
        if(k==2) {
            if(n) {
                cat*=4*n-2;
                mpz_divexact_ui(cat.get_mpz_t(),cat.get_mpz_t(),n+1);
            }
            u=cat;return;
        }
        while(i<n+hi) {
            ++i;
            auto &p=ring[i%w];
            if(i==0) {
                p[0]=1;for(int l=1;l<=k;l++) p[l]=l*p[l-1];
            } else {
                const auto &old=ring[(i-1)%w];
                p[0]=k*old[1];
                for(int l=1;l<k;l++) {
                    p[l]=((k-l)*i)*old[l+1];
                    mpz_divexact_ui(p[l].get_mpz_t(),p[l].get_mpz_t(),i+l);
                    mpz_addmul_ui(p[l].get_mpz_t(),p[l-1].get_mpz_t(),l);
                }
                p[k]=k*p[k-1];
            }
        }
        factors(f,n,lo,hi); factors(g,n,ql,qh);
        num=0;
        for(const auto &e:ts) if(n+e.t>=0) {
            tmp=e.c*f[e.t-lo]*g[e.t+e.l-ql];
            mpz_addmul(num.get_mpz_t(),tmp.get_mpz_t(),ring[(n+e.t)%w][e.l].get_mpz_t());
        }
        den=f[-lo]*g[-ql];
        if(n<100 && !mpz_divisible_p(num.get_mpz_t(),den.get_mpz_t())) abort();
        mpz_divexact(u.get_mpz_t(),num.get_mpz_t(),den.get_mpz_t());
    }
};
struct Span {int m,d,lo,hi;};
int main(int argc,char**argv) {
    auto t0=Clock::now();
    int M,W,E;cin>>M>>W>>E;
    vector<vector<Z>> A(M+1);
    for(int m=0;m<=M;m++) {
        A[m].resize(m+1);
        for(auto &a:A[m]) cin>>a;
    }
    vector<Span> spans(E);
    vector<int> last(M+1),positive(M+1),zero(M+1),bn(M+1),bd(M+1),wanted(M+1);
    vector<Z> best(M+1,-1);
    for(auto &e:spans) {
        cin>>e.m>>e.d>>e.lo>>e.hi;
        last[e.m]=max(last[e.m],e.hi);
        wanted[e.m]+=e.hi-e.lo+1;
    }
    vector<Column> cols(W+1);
    for(int k=1;k<=W;k++)cols[k].read(k);
    vector<Z> row(W+1),prev(W+1);
    Z u,u0,R,D;
    const unsigned long scale=1000000000;
    for(int s=0;s<=cols[1].cap;s++) {
        u0=(s==0);
        for(int k=1;k<=W && s<=cols[k].cap;k++) {
            cols[k].get(s,u);
            row[k]=u-u0;
            swap(u0,u);
            if(s>0 && s<=M && row[k]!=(k<=s?A[s][k]:Z(0))) abort();
        }
        int n=s-1;
        for(const auto &e:spans) if(e.lo<=n && n<=e.hi) {
            int m=e.m,d=e.d;
            R=0;D=0;
            for(int j=1;j<=m && j<d;j++)
                mpz_addmul(R.get_mpz_t(),A[m][j].get_mpz_t(),prev[d-j].get_mpz_t());
            for(int j=1;j<m && j<d;j++)
                mpz_addmul(D.get_mpz_t(),A[m-1][j].get_mpz_t(),row[d-j].get_mpz_t());
            D-=R;
            if(D<0) {cout<<"COUNTEREXAMPLE "<<m<<" "<<n<<" "<<d<<" D="<<D<<endl;return 0;}
            if(D==0)++zero[m];else ++positive[m];
            if(best[m]<0 || scale*D<best[m]*R) {
                best[m]=scale*D/R;bn[m]=n;bd[m]=d;
            }
        }
        swap(prev,row);
        for(int m=1;m<=M;m++) if(wanted[m] && last[m]==n) {
            if(positive[m]+zero[m]!=wanted[m]) abort();
            cout<<"COMPLETE m="<<m<<" pos="<<positive[m]<<" zero="<<zero[m]
                <<" min_floor_1e9_D/R="<<best[m]<<" at "<<bn[m]<<","<<bd[m]<<endl;
        }
        if(s%256==0 && chrono::duration<double>(Clock::now()-t0).count()>atoi(argv[1])) {
            for(int m=1;m<=M;m++) if(last[m]>n)
                cout<<"PARTIAL m="<<m<<" through n="<<n<<" pos="<<positive[m]
                    <<" zero="<<zero[m]<<" out of "<<wanted[m]<<endl;
            break;
        }
    }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("No C++ compiler; the additional residuals have not been convolved.")
else:
    with TemporaryDirectory() as td:
        path = Path(td)
        (path/"run.cc").write_text(src)
        build = subprocess.run([compiler,"-O2","-std=c++17",str(path/"run.cc"),
                                "-lgmpxx","-lgmp","-o",str(path/"run")],
                               capture_output=True,text=True)
        if build.returncode:
            print("GMP build unavailable:",build.stderr[:600])
        else:
            subprocess.run([str(path/"run"),str(max(1,int(284-(monotonic()-start))))],
                           input="\n".join(data)+"\n",text=True,check=True)
print("seconds",round(monotonic()-start,2))
```
