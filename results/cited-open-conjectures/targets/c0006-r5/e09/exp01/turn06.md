```python
import itertools as it
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
import networkx as nx

# Close the sparse U layer using a necessary condition on the anchor masks.
# Five vertex-disjoint A-u-B paths give five C5s sharing only the two
# degree-12 anchors. Their total deficit is <=18, so one C5 has deficit <=3.
# Otherwise a vertex cut of size <=4 hits all these paths (vertex Menger).
# Hence there are disjoint S,T in U with
#   |S|-|N_A(S)| + |T|-|N_B(T)| >= 2.
# Either one side has deficiency >=2, or both have deficiency >=1.
# An independent subset of U has a matching to each side by alpha<=12.
# Two adjacent remainder vertices have disjoint nonempty neighbourhoods on
# either side. Thus deficiency >=1 requires at least three vertices.
# In the second case S,T are complementary triples.
def submasks(s):
    v = s
    while v:
        yield v
        v = (v - 1) & s
    yield 0

def analyse(g):
    h = [sum(1 << j for j in g[i]) for i in range(6)]
    I = [s for s in range(64) if all(not (h[i] & s) for i in range(6) if s >> i & 1)]
    alpha = [max(u.bit_count() for u in I if not u & ~s) for s in range(64)]
    code = sum(int(g.has_edge(i, j)) << (i*(i-1)//2+j) for i in range(6) for j in range(i))
    if alpha[63] >= 5:
        return code, "five-independent", []
    e = g.number_of_edges()
    def possible(s, k):
        # TA is >=27-e, since E=144+e+TA-sum_B(deficit).
        if k < 0 or k*alpha[63] + (11-k)*alpha[63 ^ s] < 27-e:
            return False
        ii = [v for v in I if v & s == v]
        maximal = [v for v in ii if not any(z != v and z & v == v for z in ii)]
        # Enlarging masks to maximal independent sets preserves all local
        # Hall inequalities. Repetition accounts also for fewer than k masks.
        return any(all(sum(bool(v & u) for v in cols) >= u.bit_count() for u in ii)
                   for cols in it.combinations_with_replacement(maximal, k))
    single = [s for s in range(1,64) if possible(s, s.bit_count()-2)]
    if single:
        raise AssertionError(("single-side deficiency not yet covered", code, single))
    pairs = [s for s in range(1,64) if s.bit_count()==3 and s < (63 ^ s)
             and possible(s, 2) and possible(63 ^ s, 2)]
    def edgecount(s):
        return sum((h[i]&s).bit_count() for i in range(6) if s>>i&1)//2
    assert all(edgecount(s)==edgecount(63 ^ s)==1 for s in pairs)
    # Quotient by Aut(U) and by simultaneous interchange of the sides.
    aut = list(nx.algorithms.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
    def images(s):
        for p in aut:
            x=sum(1<<p[i] for i in range(6) if s>>i&1)
            yield min(x,63^x)
    pairs=[s for s in pairs if s==min(images(s))]
    return code, "cut", pairs

jobs=[]
summary=Counter()
for g in nx.graph_atlas_g():
    if len(g)!=6 or g.number_of_edges()>4 or any(nx.triangles(g).values()):
        continue
    e=g.number_of_edges()
    code,reason,pairs=analyse(g)
    summary[e, reason if reason=="five-independent" else ("tables" if pairs else "no-cut")]+=1
    jobs.extend((code,s) for s in pairs)
print("All sparse U by (edges, disposition):", sorted(summary.items()),flush=True)
print("Surviving (U code, first triple) up to symmetry:",jobs,flush=True)

src=r"""
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
int h[6],e;
bool ind[64];
int pc(unsigned x){return __builtin_popcount(x);}
int ct(unsigned x){return __builtin_ctz(x);}
struct Tab{
    array<int,12> m={};
    int a[6]={},hit[64]={},ta=0;
};
vector<Tab> table(int s){
    int end[2],iso=-1,nend=0;
    for(int z=s;z;z&=z-1){
        int i=ct(z);
        if(h[i]&s)end[nend++]=i;else iso=i;
    }
    if(nend!=2||iso<0)abort();
    // Exactly two nonempty projections: the adjacent endpoints require
    // separate columns, and the isolated vertex must hit both by Hall.
    int u=(1<<iso)|(1<<end[0]),v=(1<<iso)|(1<<end[1]);
    vector<Tab> ans;
    vector<int> ordinary;
    for(int m=0;m<64;++m)if(ind[m]&&!(m&s))ordinary.push_back(m);
    sort(ordinary.begin(),ordinary.end(),[](int a,int b){
        return pc(a)!=pc(b)?pc(a)>pc(b):a<b;
    });
    Tab t;
    for(int a=0;a<64;++a)if(ind[a]&&(a&s)==u)
    for(int b=0;b<64;++b)if(ind[b]&&(b&s)==v){
        t.m[0]=a;t.m[1]=b;t.m[11]=0;
        auto fill=[&](auto &self,int j,int p,int total)->void{
            if(p==11){
                if(total<27-e)return;
                Tab r;r.m=t.m;r.ta=total;
                int one[6]={};
                for(int i=0;i<12;++i)
                    for(int z=r.m[i];z;z&=z-1){++r.a[ct(z)];one[ct(z)]|=1<<i;}
                for(int i=0;i<6;++i)if(!r.a[i] || r.a[i]+pc(h[i])>=12)return;
                for(int m=1;m<64;++m){
                    r.hit[m]=r.hit[m&(m-1)]|one[ct(m)];
                    if(ind[m]&&pc(r.hit[m])<pc(m))return;
                }
                ans.push_back(r);return;
            }
            for(int i=j;i<(int)ordinary.size();++i){
                int m=ordinary[i];
                if(total+(11-p)*pc(m)<27-e)break;
                t.m[p]=m;self(self,i,p+1,total+pc(m));
            }
        };
        fill(fill,0,2,pc(a)+pc(b));
    }
    return ans;
}
bool aug(int j,int alive,const Tab &A,const Tab &B,int &vis,int *mate){
    int z=alive&~A.hit[B.m[j]]&~vis;
    while(z){
        int i=ct(z);vis|=1<<i;
        if(mate[i]<0||aug(mate[i],alive,A,B,vis,mate)){mate[i]=j;return true;}
        z&=~vis;
    }
    return false;
}
bool alphaOK(const Tab&A,const Tab&B){
    for(int s=0;s<64;++s)if(ind[s]){
        int a=4095^A.hit[s],b=4095^B.hit[s],target=pc(a)+pc(b)+pc(s)-12;
        if(target>min(pc(a),pc(b)))return false;
        int mate[12];fill(mate,mate+12,-1);
        while(b&&target>0){
            int j=ct(b),vis=0;b&=b-1;target-=aug(j,a,A,B,vis,mate);
        }
        if(target>0)return false;
    }
    return true;
}
int main(){
    int code,s;
    while(cin>>code>>s){
        fill(h,h+6,0);e=0;
        for(int i=0;i<6;++i)for(int j=0;j<i;++j)if(code>>(i*(i-1)/2+j)&1){
            h[i]|=1<<j;h[j]|=1<<i;++e;
        }
        for(int m=0;m<64;++m){
            ind[m]=true;
            for(int z=m;z;z&=z-1)if(h[ct(z)]&m)ind[m]=false;
        }
        auto as=table(s),bs=table(63^s);
        long long degrees=0,edges=0,sat=0,alpha=0,newcase=0;
        map<array<int,3>,int> hist;
        set<string> emitted;
        for(auto &A:as)for(auto &B:bs){
            bool ok=true;
            for(int i=0;i<6;++i)if(A.a[i]+B.a[i]+pc(h[i])>12){ok=false;break;}
            if(!ok)continue;
            ++degrees;
            int E=144+e+A.ta;
            for(int m:B.m)E-=pc(A.hit[m])-pc(m);
            if(E<171)continue;
            ++edges;
            unsigned g[30]={};int def[30];
            auto add=[&](int i,int j){g[i]|=1u<<j;g[j]|=1u<<i;};
            for(int i=0;i<6;++i)g[i]=h[i];
            for(int i=0;i<12;++i){
                for(int z=A.m[i];z;z&=z-1)add(ct(z),i+6);
                for(int z=B.m[i];z;z&=z-1)add(ct(z),i+18);
                for(int j=0;j<12;++j)if(!(A.m[i]&B.m[j]))add(i+6,18+j);
            }
            int E2=0;
            for(int i=0;i<30;++i){
                def[i]=12-pc(g[i]);E2+=pc(g[i]);if(def[i]<0)abort();
                for(int j=0;j<i;++j){
                    if(g[i]>>j&1){if(g[i]&g[j])abort();}
                    else if(!(g[i]&g[j]))ok=false;
                }
            }
            if(E2!=2*E)abort();
            if(!ok)continue;
            ++sat;if(!alphaOK(A,B))continue;++alpha;
            int dmin=100;
            for(int i=0;i<30;++i)if(!def[i])for(unsigned z=g[i];z;z&=z-1){
                int j=ct(z);if(j>=i||def[j])continue;
                for(unsigned r=((1u<<30)-1)&~(g[i]|g[j]);r;r&=r-1){
                    int u=ct(r),x=40,y=40;
                    for(unsigned l=g[i]&g[u];l;l&=l-1)x=min(x,def[ct(l)]);
                    for(unsigned l=g[j]&g[u];l;l&=l-1)y=min(y,def[ct(l)]);
                    dmin=min(dmin,def[u]+x+y);
                }
            }
            vector<int> rep,w;
            for(int i=0;i<30;++i){
                int j=0;while(j<(int)rep.size()&&g[i]!=g[rep[j]])++j;
                if(j==(int)w.size()){rep.push_back(i);w.push_back(0);}++w[j];
            }
            int t=w.size();++hist[{E,t,dmin}];
            if(dmin<=3 || (E==171&&t<12))continue;
            ++newcase;
            string out;
            for(int k:w)out+=to_string(k)+",";
            out+=" ";for(int i=0;i<t;++i)for(int j=0;j<i;++j)
                out+=char('0'+((g[rep[i]]>>rep[j])&1));
            if(emitted.insert(out).second)cout<<"G "<<E<<" "<<out<<"\n";
        }
        cout<<"U "<<code<<" S "<<s<<" A "<<as.size()<<" B "<<bs.size()
            <<" pairs "<<(long long)as.size()*bs.size()<<" degree_OK "<<degrees
            <<" edge_OK "<<edges<<" saturated "<<sat<<" alpha_OK "<<alpha
            <<" new_target_tables "<<newcase<<"\n";
        for(auto [k,v]:hist)cout<<"H "<<k[0]<<" "<<k[1]<<" "<<k[2]<<" "<<v<<"\n";
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],input="".join(f"{c} {s}\n" for c,s in jobs),
                   text=True,check=True)
```
