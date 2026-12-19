```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import time

# Self-contained: no files from an earlier sandbox run are needed.
K = 5

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def contexts():
    for ds in product(range(4), repeat=3):
        d, e, f = ds
        if not any(ds):
            continue
        fixed = [None]
        if d and f:
            total = K-d-f
            fixed = [(m,n,B,total-m-n-B)
                     for m in range(total+1) for n in range(total-m+1)
                     if m+n >= 2 for B in range(total-m-n+1)]
        slots = [([None] if not x else range(1-K,-x) if j<2 else range(1,K-x))
                 for j,x in enumerate(ds)]
        for fix in fixed:
            for q in product(*slots):
                if fix is not None:
                    m,n,B,c = fix
                    if not 1 <= q[0]+m+n+d <= m+n-1:
                        continue
                yield ds,q,fix

terms = []
for h in range(6):
    for j in range(6-h):
        for k in range(6-h-j):
            l = K-h-j-k
            for z,p,r in product(range(j+k+1),range(l+1),range(h+k+1)):
                top = (0,0,z+p,r,l-p)
                bot = (-h-z-p,h+k-r,h+z+p,h+k,0)
                terms.append(((h,j,k,l),top,bot,comb(j+k,z)*comb(l,p)*comb(h+k,r)))

@lru_cache(None)
def expand(t,a):
    return tuple((a-i,comb(t,i)) for i in range(t+1))

def atoms(ds,q,fix,step):
    out = defaultdict(Counter)
    for mark,top,bot,wt in terms:
        if fix is not None:
            m,n,B,c = fix
            h,j,k,l = mark
            wt *= C(m,h)*C(B,j)*C(c,k)*C(n,m+n+ds[0]+bot[0])
            mark = (0,0,0,l)
        if not wt:
            continue
        opts = []
        for t in range(int(fix is not None),5):
            shift = bot[t]+(step if t>=2 else 0)
            if t>=2 and ds[t-2]:
                wt *= C(top[t]-ds[t-2],q[t-2]+shift)
                if not wt:
                    break
            else:
                opts.append(expand(top[t],shift))
        if not wt:
            continue
        row = out[mark]
        for choice in product(*opts):
            v = wt
            for _,a in choice:
                v *= a
            row[tuple(s for s,_ in choice)] += v
    return out

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using I=int64_t; using W=__int128; using Key=uint32_t;
using Vec=array<int,4>;
struct Atom{int id; I w;};
using Row=vector<Atom>;
using Poly=vector<pair<Key,I>>;
I bin(int n,int k){
    if(k<0 || k>n) return 0;
    I v=1; for(int i=1;i<=k;i++) v=v*(n-i+1)/i; return v;
}
string dec(W x){
    if(x<0) return "-"+dec(-x);
    if(x<10) return string(1,char('0'+int(x)));
    return dec(x/10)+char('0'+int(x%10));
}
I Q[8][2][8][8]{};
int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    int nf; cin>>nf; assert(1<=nf && nf<=4);
    for(int J=0;J<8;J++) for(int p=0;p<2;p++) for(int k=0;k<=J;k++){
        I f[8]{};
        for(int v=0;v<=J;v++){
            I a=1;
            for(int i=0;i<k;i++) a*=v-i;
            for(int i=k;i<J;i++) a*=v+p+1+i;
            f[v]=a;
        }
        for(int r=0;r<=J;r++){
            Q[J][p][k][r]=f[0]; assert(f[0]>=0 && (r>=k || !f[0]));
            for(int i=0;i<J-r;i++) f[i]=f[i+1]-f[i];
        }
    }
    map<Vec,array<Row,3>> groups;
    map<Vec,int> ids; vector<Vec> shifts;
    for(int z=0;z<3;z++){
        int n; cin>>n;
        for(int i=0;i<n;i++){
            Vec mark; for(auto &x:mark) cin>>x;
            auto &row=groups[mark][z]; int count; cin>>count;
            for(int j=0;j<count;j++){
                Vec s{}; I w;
                for(int q=0;q<nf;q++){cin>>s[q];assert(abs(s[q])<=7);}
                cin>>w; assert(w>0);
                auto a=ids.emplace(s,shifts.size());
                if(a.second) shifts.push_back(s);
                row.push_back({a.first->second,w});
            }
        }
    }
    const int N=shifts.size();
    vector<Key> tab(size_t(N)*N);
    for(int i=0;i<N;i++) for(int j=0;j<N;j++){
        Key s=0,k=0;
        for(int q=0;q<nf;q++){
            s|=Key(shifts[i][q]+shifts[j][q]+16)<<(5*q);
            k|=Key(abs(shifts[i][q]-shifts[j][q])/2)<<(3*q);
        }
        tab[size_t(i)*N+j]=(s<<(3*nf))|k;
    }
    vector<Poly> parts;
    vector<W> norms;
    map<Vec,vector<pair<int,I>>> unions;
    for(auto a=groups.begin();a!=groups.end();a++) for(auto b=a;b!=groups.end();b++){
        unordered_map<Key,I> tmp; W bound=0;
        auto add=[&](const Row& x,const Row& y,int c,bool triangle){
            for(size_t i=0;i<x.size();i++){
                auto t=&tab[size_t(x[i].id)*N];
                for(size_t j=triangle?i:0;j<y.size();j++){
                    W val=W(c)*x[i].w*y[j].w*(triangle && i!=j?2:1);
                    bound+=val>=0?val:-val;
                    assert(bound<=numeric_limits<I>::max());
                    tmp[t[y[j].id]]+=I(val);
                }
            }
        };
        add(a->second[1],b->second[1],a==b?1:2,a==b);
        add(a->second[0],b->second[2],-1,false);
        if(a!=b) add(b->second[0],a->second[2],-1,false);
        Poly v; W norm=0;
        for(auto kv:tmp) if(kv.second){v.push_back(kv);norm+=abs(kv.second);}
        if(v.empty()) continue;
        int idx=parts.size(); parts.push_back(move(v)); norms.push_back(norm);
        Vec u;
        auto gen=[&](auto &self,int j,I w)->void{
            if(j==4){unions[u].emplace_back(idx,w);return;}
            int x=a->first[j],y=b->first[j];
            for(int i=max(x,y);i<=x+y;i++){
                u[j]=i;
                self(self,j+1,w*bin(i,x)*bin(x,x+y-i));
            }
        };
        gen(gen,0,1);
    }
    I fibers=0,mixed=0,pos=0,neg=0,negfib=0;
    Key mask=(Key(1)<<(3*nf))-1;
    vector<W> tensor;
    for(auto &ug:unions){
        unordered_map<Key,I> agg; W bd=0;
        for(auto vw:ug.second){
            auto idx=vw.first; I w=vw.second;
            bd+=norms[idx]*w;
            assert(bd<=numeric_limits<I>::max());
            for(auto kv:parts[idx]) agg[kv.first]+=kv.second*w;
        }
        Poly entries; entries.reserve(agg.size());
        for(auto kv:agg) if(kv.second) entries.push_back(kv);
        sort(entries.begin(),entries.end());
        for(size_t i=0;i<entries.size();){
            Key s=entries[i].first>>(3*nf); size_t j=i;
            int J[4]{},p[4]{},stride[4]{};
            bool minus=false,plus=false;
            while(j<entries.size() && (entries[j].first>>(3*nf))==s){
                Key k=entries[j].first&mask;
                for(int d=0;d<nf;d++,k>>=3) J[d]=max(J[d],int(k&7));
                minus|=entries[j].second<0; plus|=entries[j].second>0; j++;
            }
            fibers++; mixed+=minus&&plus;
            int sz=1; W check=bd;
            for(int d=0;d<nf;d++){
                p[d]=(s>>(5*d))&1;
                stride[d]=sz; sz*=J[d]+1;
                for(int h=0;h<J[d];h++){
                    W next;
                    assert(!__builtin_mul_overflow(check,W(J[d]+p[d]+1+h),&next));
                    check=next;
                }
            }
            tensor.assign(sz,0);
            for(size_t l=i;l<j;l++){
                Key k=entries[l].first&mask; int loc=0;
                for(int d=0;d<nf;d++,k>>=3) loc+=(k&7)*stride[d];
                tensor[loc]=entries[l].second;
            }
            for(int d=0;d<nf;d++) if(J[d]){
                int t=stride[d],block=t*(J[d]+1);
                for(int b=0;b<sz;b+=block) for(int h=0;h<t;h++)
                    for(int r=J[d];r>=0;r--){
                        W g=0;
                        for(int k=0;k<=r;k++) g+=tensor[b+h+t*k]*Q[J[d]][p[d]][k][r];
                        tensor[b+h+t*r]=g;
                    }
            }
            bool bad=false;
            for(int r=0;r<sz;r++){
                pos+=tensor[r]>0;
                if(tensor[r]<0){
                    if(!neg){
                        cerr<<"U"; for(auto t:ug.first) cerr<<" "<<t;
                        cerr<<"; (sum,J,r)";
                        for(int d=0;d<nf;d++) cerr<<" ("<<int((s>>(5*d))&31)-16<<","<<J[d]<<","<<(r/stride[d])%(J[d]+1)<<")";
                        cerr<<"; coefficient "<<dec(tensor[r])<<"\n";
                    }
                    neg++; bad=true;
                }
            }
            negfib+=bad; i=j;
        }
    }
    cout<<fibers<<" "<<mixed<<" "<<pos<<" "<<neg<<" "<<negfib<<"\n";
}
'''

started = time.monotonic()
with TemporaryDirectory(prefix="k5cert_") as tmp:
    root = Path(tmp)
    (root/"cert.cpp").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3",str(root/"cert.cpp"),"-o",str(root/"cert")],check=True)
    stats = defaultdict(lambda:[0]*7)
    badctx = []
    print("indices: slots, two-endpoint slots, fibers, mixed before basis change, positive basis coefficients, negative basis coefficients, negative fibers",flush=True)
    for ds,q,fix in contexts():
        key = tuple(i+3 for i,d in enumerate(ds) if d)
        st = stats[key]
        st[0] += 1
        rows = [atoms(ds,q,fix,x) for x in (-1,0,1)]
        if not rows[0] or not rows[2]:
            continue
        st[1] += 1
        nf = 5-len(key)-int(fix is not None)
        inp = [str(nf)]
        for row in rows:
            inp.append(str(len(row)))
            for mark,d in row.items():
                inp.append(" ".join(map(str,(*mark,len(d)))))
                inp.extend(" ".join(map(str,(*k,v))) for k,v in d.items())
        ret = subprocess.run([str(root/"cert")],input="\n".join(inp),text=True,capture_output=True)
        if ret.returncode:
            raise RuntimeError((ds,q,fix,ret.returncode,ret.stderr))
        vals = list(map(int,ret.stdout.split()))
        assert len(vals)==5
        for i,v in enumerate(vals,2):
            st[i] += v
        if vals[3]:
            badctx.append((ds,q,fix,vals[3],ret.stderr.strip()))
        if len(key)==1:
            print("single",ds,q,vals,round(time.monotonic()-started,1),flush=True)
    for key in sorted(stats):
        print(key,stats[key])
    print("TOTAL",[sum(v[i] for v in stats.values()) for i in range(7)])
    print("NEGATIVE CONTEXTS",len(badctx))
    for b in badctx:
        print(b)
```
