```python
import os
import shutil
import subprocess
import tempfile
import time
from math import comb

# For p > h and d = n-p, Lucas gives binom(n,k) = binom(d,k) mod p
# for 0 <= k <= h (zero if k>d). Reflection doubles this half-sum:
# the central coefficient is zero mod p. Use the two even tests 1
# and (n-2k)^2. The sign (-1)^k is constant on each radius, so the
# unsigned contributions of the even and odd radii must match.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
struct Vec { int x,y; };
struct Prime { int p,d; vector<Vec> a; };
struct Sub { int key, len; array<int,3> j{}; };
struct State { int e=0,o=0; array<int,3> E{}, O{}; };
static int mod(int a,int p){a%=p;return a<0?a+p:a;}
static int rad(int k,int h,int m){int u=mod(k-h,2*m);return min(u,2*m-u);}
static bool prime(int p){
    for(int q=2;q*q<=p;++q) if(p%q==0)return false;
    return p>=2;
}
static vector<Prime> stages(int n){
    vector<Prime> out;
    for(int p=n-1;p>n/2;--p)if(prime(p)){
        int d=n-p, b=1;
        Prime st{p,d,{}};
        vector<int> inv(d+1);
        inv[1]=1;
        for(int k=2;k<=d;++k)inv[k]=p-int(int64_t(p/k)*inv[p%k]%p);
        for(int k=0;k<=d;++k){
            int z=mod(d-2*k,p);
            st.a.push_back({b,int(int64_t(b)*z%p*z%p)});
            if(k<d)b=int(int64_t(b)*(d-k)%p*inv[k+1]%p);
        }
        out.push_back(std::move(st));
    }
    return out;
}
static vector<Sub> subsets(const vector<int>& js,const vector<Vec>& v,int p){
    vector<Sub> a{{0,0,{}}};
    for(int j:js){
        size_t lim=a.size();
        for(size_t t=0;t<lim;++t){
            Sub u=a[t]; if(u.len==3)continue;
            u.j[u.len++]=j;
            u.key=((u.key/p+v[j].x)%p)*p+(u.key%p+v[j].y)%p;
            a.push_back(u);
        }
    }
    return a;
}
static void check_prefix(const vector<Prime>& ps,int stage,int h,int m,
                         const vector<char>& seen,const vector<State>& states){
    vector<int> js;
    for(int j=1;j<m;++j)if(seen[j])js.push_back(j);
    assert(js.size()<=20);
    vector<int> expected, actual;
    for(int mask=0;mask<(1<<js.size());++mask){
        int e=0,o=0;
        vector<char> take(m+1);
        for(size_t i=0;i<js.size();++i)if(mask&(1<<i)){
            take[js[i]]=1;
            if(js[i]&1)++o;else ++e;
        }
        if(e>3||o>3)continue;
        bool ok=true;
        for(int t=0;t<=stage;++t){
            int x=0,y=0;
            for(int k=0;k<=ps[t].d;++k)if(take[rad(k,h,m)]){
                int sign=(k&1)?-1:1;
                x+=sign*ps[t].a[k].x;y+=sign*ps[t].a[k].y;
            }
            if(mod(x,ps[t].p)||mod(y,ps[t].p)){ok=false;break;}
        }
        if(ok)expected.push_back(mask);
    }
    for(const State& st:states){
        int mask=0;
        for(int i=0;i<st.e;++i)mask|=1<<(lower_bound(js.begin(),js.end(),st.E[i])-js.begin());
        for(int i=0;i<st.o;++i)mask|=1<<(lower_bound(js.begin(),js.end(),st.O[i])-js.begin());
        actual.push_back(mask);
    }
    sort(actual.begin(),actual.end());assert(expected==actual);
}
int main(int argc,char** argv){
    int s=atoi(argv[1]),m0=atoi(argv[2]),m1=atoi(argv[3]);
    int h=15*s+2,n=2*h;auto ps=stages(n);
    int peak=0;int64_t transitions=0,passed=0;
    for(int m=m0;m<=m1;++m){
        vector<char> seen(m+1);
        vector<int> stamp(m+1,-1);
        vector<Vec> v(m+1);
        vector<State> states(1);
        int known=0,k0=0;
        for(int t=0;t<(int)ps.size();++t){
            const auto& st=ps[t];int p=st.p,d=st.d;
            vector<int> enter[2];
            while(k0<=d){
                int j=rad(k0++,h,m);
                if(j&&j<m&&!seen[j]){
                    seen[j]=1;++known;enter[j&1].push_back(j);
                }
            }
            auto weight=[&](int j){
                if(stamp[j]!=t){
                    int x=0,y=0;
                    for(int sign:{-1,1})
                        for(int k=mod(h+sign*j,2*m);k<=d;k+=2*m){
                            x+=st.a[k].x;y+=st.a[k].y;
                        }
                    v[j]={x%p,y%p};stamp[j]=t;
                }
                return v[j];
            };
            for(auto& par:enter)for(int j:par)weight(j);
            auto ev=subsets(enter[0],v,p),od=subsets(enter[1],v,p);
            sort(ev.begin(),ev.end(),[](const Sub& a,const Sub& b){return a.key<b.key;});
            vector<State> next;
            for(const auto& old:states){
                int x=0,y=0;
                for(int i=0;i<old.e;++i){auto w=weight(old.E[i]);x-=w.x;y-=w.y;}
                for(int i=0;i<old.o;++i){auto w=weight(old.O[i]);x+=w.x;y+=w.y;}
                for(const Sub& b:od){
                    if(b.len+old.o>3)continue;
                    int target=mod(x+b.key/p,p)*p+mod(y+b.key%p,p);
                    auto it=lower_bound(ev.begin(),ev.end(),target,
                                        [](const Sub& a,int key){return a.key<key;});
                    for(;it!=ev.end()&&it->key==target;++it){
                        if(it->len+old.e>3)continue;
                        State u=old;
                        for(int i=0;i<it->len;++i)u.E[u.e++]=it->j[i];
                        for(int i=0;i<b.len;++i)u.O[u.o++]=b.j[i];
                        if(known!=m-1||(u.e==3&&u.o==3))next.push_back(u);
                    }
                }
            }
            states.swap(next);++transitions;peak=max(peak,int(states.size()));
            if(s==273&&m==193&&t<2)check_prefix(ps,t,h,m,seen,states);
            if(states.empty())break;
        }
        assert(known==m-1);
        for(auto& u:states){
            assert(u.e==3&&u.o==3);++passed;
            cout<<"SURVIVOR "<<s<<" "<<m;
            for(int j:u.E)cout<<" "<<j;for(int j:u.O)cout<<" "<<j;cout<<"\n";
        }
    }
    cout<<"DONE "<<s<<" "<<m0<<" "<<m1<<" stages "<<transitions
        <<" peak "<<peak<<" modular survivors "<<passed<<"\n";
}
"""

def exact(s, m, A, B):
    n = 30*s+4
    h, L = n//2, 2*m
    residues = {j%L for a in A+B for j in (a,-a)}
    b, moments = 1, [0]*5
    for k in range(n+1):
        if (k-h)%L in residues:
            u = -b if k&1 else b
            for i in range(5):
                moments[i] += u
                u *= k
        b = b*(n-k)//(k+1)
    if moments[:4] == [0]*4:
        print("EXACT COUNTEREXAMPLE:", s, n, m, A, B, moments[:4],
              "m4 mod 16777213:", moments[4]%16777213, flush=True)
        raise SystemExit

end = time.monotonic()+270
with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td,"screen")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    total_cases = total_pairs = exact_rejections = 0
    for s in range(273,401):
        last = (15*s+2)//2
        for a in range(193,last+1,384):
            b = min(a+383,last)
            try:
                result = subprocess.run([exe,str(s),str(a),str(b)],capture_output=True,
                                        text=True,check=True,timeout=max(0.1,end-time.monotonic()))
            except subprocess.TimeoutExpired:
                print("STOP before uncertified batch", (s,a,b),
                      "completed cases, triple pairs, exact rejections:",
                      total_cases,total_pairs,exact_rejections,flush=True)
                raise SystemExit
            for ln in result.stdout.splitlines():
                if ln.startswith("SURVIVOR"):
                    _,ss,mm,*js=ln.split()
                    jj=tuple(map(int,js))
                    exact(int(ss),int(mm),jj[:3],jj[3:])
                    exact_rejections+=1
                else:
                    print(ln,flush=True)
            total_cases+=b-a+1
            total_pairs+=sum(comb((m-1)//2,3)*comb(m//2,3) for m in range(a,b+1))
        print("FULL admissible m range closed for s =",s,
              "cumulative additional cases, triple pairs, exact rejections:",
              total_cases,total_pairs,exact_rejections,flush=True)
```
