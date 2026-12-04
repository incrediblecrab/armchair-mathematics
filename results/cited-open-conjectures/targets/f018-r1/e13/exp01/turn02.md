```python
from pathlib import Path
import subprocess, sys
work = Path("/tmp/k5_24_zx3yf5_a")
sys.path.insert(0,str(work))
from k5 import contexts, atoms

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using I=long long;
using W=__int128;
using Key=uint32_t;
struct Atom { int id; I w; };
using Row=vector<Atom>;
using Poly=vector<pair<Key,I>>;
int nf;
I choose(int n,int k){
    if(k<0 || k>n) return 0;
    I t=1;
    for(int i=1;i<=k;i++) t=t*(n-i+1)/i;
    return t;
}
string dec(W x){
    if(x<0) return "-"+dec(-x);
    if(x<10) return string(1,char('0'+int(x)));
    return dec(x/10)+char('0'+int(x%10));
}
I Q[8][2][8][8]{};
void basis(){
    for(int J=0;J<8;J++) for(int p=0;p<2;p++) for(int k=0;k<=J;k++){
        I f[8]{};
        for(int v=0;v<=J;v++){
            I a=1;
            for(int i=0;i<k;i++) a*=v-i;
            for(int i=k;i<J;i++) a*=v+p+1+i;
            f[v]=a;
        }
        for(int r=0;r<=J;r++){
            Q[J][p][k][r]=f[0];
            assert(f[0]>=0 && (r>=k || !f[0]));
            for(int i=0;i<J-r;i++) f[i]=f[i+1]-f[i];
        }
    }
}
int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    if(!(cin>>nf)) return 1;
    assert(1<=nf && nf<=4);
    basis();
    map<array<int,4>,array<Row,3>> groups;
    map<array<int,4>,int> ids;
    vector<array<int,4>> shifts;
    for(int z=0;z<3;z++){
        int n; cin>>n;
        for(int i=0;i<n;i++){
            array<int,4> mark; for(auto &x:mark) cin>>x;
            auto &row=groups[mark][z]; int count; cin>>count;
            for(int j=0;j<count;j++){
                array<int,4> s{}; I w;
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
    map<array<int,4>,vector<pair<int,I>>> unions;
    for(auto a=groups.begin();a!=groups.end();a++) for(auto b=a;b!=groups.end();b++){
        unordered_map<Key,I> tmp;
        W bound=0;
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
        array<int,4> u;
        auto gen=[&](auto &self,int j,I w)->void{
            if(j==4){unions[u].emplace_back(idx,w);return;}
            int x=a->first[j],y=b->first[j];
            for(int i=max(x,y);i<=x+y;i++){
                u[j]=i;
                self(self,j+1,w*choose(i,x)*choose(x,x+y-i));
            }
        };
        gen(gen,0,1);
    }
    I fibers=0,mixed=0,pos=0,neg=0,negfib=0;
    Key mask=(Key(1)<<(3*nf))-1;
    vector<W> tensor;
    for(auto &ug:unions){
        unordered_map<Key,I> agg;
        W bd=0;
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
            Key s=entries[i].first>>(3*nf);
            size_t j=i;
            int J[4]{},p[4]{},stride[4]{};
            bool minus=false,plus=false;
            while(j<entries.size() && entries[j].first>>(3*nf)==s){
                Key k=entries[j].first&mask;
                for(int d=0;d<nf;d++,k>>=3) J[d]=max(J[d],int(k&7));
                minus|=entries[j].second<0;
                plus|=entries[j].second>0;
                j++;
            }
            fibers++; mixed+=minus&&plus;
            int sz=1; W check=bd;
            for(int d=0;d<nf;d++){
                p[d]=(s>>(5*d))&1;
                stride[d]=sz; sz*=J[d]+1;
                // Bound the l1 norm after this dimension by evaluation at v=J.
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
                int t=stride[d], block=t*(J[d]+1);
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
                    if(neg<2){
                        cerr<<"negative U"; for(auto t:ug.first) cerr<<" "<<t;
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
(work/"cert.cpp").write_text(cpp)
subprocess.run(["c++","-std=c++17","-O3",str(work/"cert.cpp"),"-o",str(work/"cert")],check=True)
driver=r'''
import subprocess
from pathlib import Path
from k5 import atoms, contexts
ROOT=Path(__file__).parent
def calc(ctx):
    ds,qs,fixed=ctx
    rows=[atoms(ds,qs,fixed,s) for s in (-1,0,1)]
    atoms.cache_clear()
    if not rows[0] or not rows[2]: return None
    nf=5-sum(bool(d) for d in ds)-int(fixed is not None)
    inp=[str(nf)]
    for row in rows:
        inp.append(str(len(row)))
        for marks,d in row.items():
            inp.append(" ".join(map(str,(*marks,len(d)))))
            inp.extend(" ".join(map(str,(*k,v))) for k,v in d.items())
    z=subprocess.run([str(ROOT/"cert")],input="\n".join(inp),text=True,capture_output=True)
    if z.returncode: raise RuntimeError((ctx,z.returncode,z.stderr))
    return list(map(int,z.stdout.split())),z.stderr.strip()
'''
(work/"driver.py").write_text(driver)
from driver import calc
from time import monotonic
for ctx in [((1,0,0),(-2,None,None),None),
            ((0,1,0),(None,-3,None),None),
            ((0,0,1),(None,None,2),None),
            ((1,1,0),(-2,-2,None),None)]:
    start=monotonic()
    print(ctx,calc(ctx),"seconds",round(monotonic()-start,2),flush=True)
```
