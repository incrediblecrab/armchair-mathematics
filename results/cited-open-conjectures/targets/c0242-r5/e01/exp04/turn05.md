```python
import os
import shutil
import subprocess
import tempfile
import time
from math import comb

# Prove a zero prefix for all m >= 193 simultaneously. In any block of
# length <= m, the radius either runs monotonically or folds once at a
# center or antipode. The folding position itself cannot be selected.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
constexpr int WMAX=193;
struct V {int x=0,y=0;};
struct Row {int p; vector<V> v;};
struct Sub {int64_t key=0; int len=0; array<unsigned char,6> j{};};
struct State {int e=0,o=0; array<unsigned char,6> E{},O{};};
int mod(int x,int p){x%=p;return x<0?x+p:x;}
vector<Sub> subsets(const vector<int>& js,const array<V,WMAX>& v,int p,int cap){
    vector<Sub> a(1);
    for(int j:js){
        size_t lim=a.size();
        for(size_t t=0;t<lim;++t){
            Sub u=a[t]; if(u.len==cap)continue;
            int x=u.key/p+v[j].x,y=u.key%p+v[j].y;
            if(x>=p)x-=p;if(y>=p)y-=p;
            u.key=int64_t(x)*p+y;u.j[u.len++]=j;a.push_back(u);
        }
    }
    return a;
}
// True means "possibly nonzero", including any resource-limited case.
// Labels are raw offsets for axis=-1, and distances to axis otherwise.
bool possible(const vector<Row>& rows,int axis,int cap){
    array<bool,WMAX> seen{};
    vector<State> states(1);
    for(const Row& r:rows){
        int p=r.p;array<V,WMAX> v{};vector<int> fresh[2];
        for(int i=0;i<(int)r.v.size();++i){
            int j=axis<0?i:abs(i-axis);
            if(axis>=0&&j==0)continue;
            if(!seen[j]){fresh[j&1].push_back(j);seen[j]=true;}
            V& w=v[j];w.x+=r.v[i].x;w.y+=r.v[i].y;
            if(w.x>=p)w.x-=p;if(w.y>=p)w.y-=p;
        }
        auto e=subsets(fresh[0],v,p,cap),o=subsets(fresh[1],v,p,cap);
        sort(e.begin(),e.end(),[](const Sub& a,const Sub& b){return a.key<b.key;});
        vector<State> next;
        const bool last=&r==&rows.back();
        if(uint64_t(states.size())*o.size()>12000000)return true;
        for(const State& st:states){
            int x=0,y=0;
            for(int t=0;t<st.e;++t){x-=v[st.E[t]].x;y-=v[st.E[t]].y;}
            for(int t=0;t<st.o;++t){x+=v[st.O[t]].x;y+=v[st.O[t]].y;}
            x=mod(x,p);y=mod(y,p);
            for(const Sub& b:o){
                if(b.len+st.o>cap)continue;
                int xx=x+b.key/p,yy=y+b.key%p;
                if(xx>=p)xx-=p;if(yy>=p)yy-=p;
                int64_t key=int64_t(xx)*p+yy;
                auto it=lower_bound(e.begin(),e.end(),key,
                                    [](const Sub& a,int64_t k){return a.key<k;});
                for(;it!=e.end()&&it->key==key;++it){
                    if(st.e+it->len>cap)continue;
                    if(last){
                        if(st.e+st.o+it->len+b.len)return true;
                    }else{
                        State u=st;
                        for(int t=0;t<it->len;++t)u.E[u.e++]=it->j[t];
                        for(int t=0;t<b.len;++t)u.O[u.o++]=b.j[t];
                        next.push_back(u);
                        if(next.size()>30000)return true;
                    }
                }
            }
        }
        states.swap(next);
    }
    return false;
}
bool forces_zero(const vector<Row>& rows){
    int w=rows.back().v.size();
    // In a single period at most six raw positions of either parity are on.
    if(w<=22&&!possible(rows,-1,6))return true;
    if(possible(rows,-1,3))return false;
    for(int a=1;a<w-1;++a)if(possible(rows,a,3))return false;
    return true;
}
int main(int argc,char** argv){
    int s=atoi(argv[1]),h=15*s+2,n=2*h,b=0,wmax=0,blocks=0;
    vector<bool> prime(n+1,true);
    for(int q=2;q*q<=n;++q)if(prime[q])
        for(int k=q*q;k<=n;k+=q)prime[k]=false;
    vector<Row> rows;
    for(int d=1;d<h;d+=2){
        int p=n-d;if(!prime[p])continue;
        int w=d-b+1;if(w>WMAX)break;
        wmax=max(wmax,w);
        // Lucas and reflection: the two necessary sums reduce modulo p
        // to the alternating sums on [0,d] of binom(d,k) times 1,(d-2k)^2.
        // [0,b) is already known zero. Form the binomials from k=d down.
        Row row{p,vector<V>(w)};int c=1;
        array<int,WMAX+1> inv{};inv[1]=1;
        for(int l=0;l<w;++l){
            int z=mod(2*l-d,p);
            row.v[w-1-l]={c,int(int64_t(c)*z%p*z%p)};
            if(l+1<w){
                int j=l+1;
                if(j>1)inv[j]=p-int(int64_t(p/j)*inv[p%j]%p);
                c=int(int64_t(c)*(d-l)%p*inv[j]%p);
            }
        }
        rows.push_back(std::move(row));
        if(forces_zero(rows)){
            b=d+1;++blocks;rows.clear();
            // If m<=h/3 a full period fits; otherwise [h-2m,h-m]
            // visits every radius. Both intervals end by floor(2h/3).
            if(d>=2*h/3){cout<<1<<" "<<b<<" "<<wmax<<" "<<blocks<<"\n";return 0;}
        }
    }
    cout<<0<<" "<<b<<" "<<wmax<<" "<<blocks<<"\n";
}
"""

end = time.monotonic() + 267
first, last = 273, 4096
pref = [0]
for m in range(1, (15*last+2)//2+1):
    pref.append(pref[-1] + comb((m-1)//2,3)*comb(m//2,3))

with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td, "prefix")
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    successes = cases = pairs = blocks = max_width = 0
    misses = []
    completed = first-1
    for s in range(first,last+1):
        try:
            run = subprocess.run([exe,str(s)],capture_output=True,text=True,check=True,
                                 timeout=max(0.1,end-time.monotonic()))
        except subprocess.TimeoutExpired:
            break
        ok, b, w, nb = map(int,run.stdout.split())
        completed = s
        if ok:
            successes += 1
            max_width = max(max_width,w)
            blocks += nb
            M = (15*s+2)//2
            cases += M-192
            pairs += pref[M]-pref[192]
        else:
            misses.append((s,b))
        if s in (273,314,400) or s%250==0:
            print("through s",s,"certified sizes",successes,"inconclusive",len(misses),
                  "largest certified block width",max_width,flush=True)
        if time.monotonic() > end:
            break
    print("attempted s inclusive",first,completed,"certified sizes",successes,
          "inconclusive (s, length of forced zero prefix)",misses,
          "certified (s,m) with m>=193",cases,"triple pairs excluded",pairs,
          "certified zero blocks",blocks,"max block width for certified sizes",max_width)
```
