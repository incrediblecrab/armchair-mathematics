```python
from pathlib import Path
from collections import Counter, defaultdict
from itertools import permutations
import hashlib, json, shutil, subprocess, tempfile, time
import networkx as nx

# Census R by an INTERNAL maximum-degree vertex w. Fix the entire
# B=R-N_R[w], including any extra components. It must contain a hole:
# otherwise w and one roaming cop suffice. Hence |B|>=4, so the turn-3
# census already covers every residual of order <=9.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using M=uint32_t;
using G=array<M,24>;
M bit(int i){return M(1)<<i;}
int ix(M x){return __builtin_ctz(x);}
int pop(M x){return __builtin_popcount(x);}
void edge(G &g,int i,int j){g[i]|=bit(j);g[j]|=bit(i);}
G add(G g,int n,M t){for(M z=t;z;z&=z-1)edge(g,n,ix(z));return g;}
bool path(const G&g,int u,M blocked,int dep){
    M t=g[u]&~blocked;
    if(dep==5)return t;
    for(;t;t&=t-1)if(path(g,ix(t),blocked|g[u]|bit(u),dep+1))return true;
    return false;
}
bool p6(const G&g,int n){
    for(int u=n-1;u>=0;--u)if(path(g,u,bit(u),1))return true;
    return false;
}
// Robber on [0,h), cops on [0,n). lo and hi are respectively a
// subgraph and a supergraph of every legal completion.
bool trap(const G&lo,const G&hi,int n,int h,int k,int&depth,int&ci,int&cj){
    M all=bit(h)-1,L[24],H[24],T[24][24],A[24][24],F[24][24];
    int m=k==1?1:n;
    for(int i=0;i<n;++i){L[i]=lo[i]|bit(i);H[i]=(hi[i]|bit(i))&all;}
    for(int i=0;i<n;++i)for(int j=0;j<m;++j)
        if(!(T[i][j]=all&~(L[i]|(k==2?L[j]:0)))){
            depth=0;ci=i;cj=j;return false;
        }
    for(depth=1;;++depth){
        for(int i=0;i<n;++i)for(int j=0;j<m;++j){
            M a=0;
            for(M t=T[i][j];t;t&=t-1)a|=H[ix(t)];
            A[i][j]=a;
        }
        for(int i=0;i<n;++i)for(int j=0;j<m;++j){
            M a=T[i][j];
            for(M t=L[i];t;t&=t-1)a&=A[ix(t)][j];
            F[i][j]=a;
        }
        bool ch=false;
        for(int i=0;i<n;++i)for(int j=0;j<m;++j){
            M a=T[i][j];
            if(k==1)a=F[i][0];
            else for(M t=L[j];t;t&=t-1)a&=F[i][ix(t)];
            if(!a){ci=i;cj=j;return false;}
            ch|=a!=T[i][j];T[i][j]=a;
        }
        if(!ch)return true;
    }
}
// Note: in the two-cop transition F must NOT intersect the old
// T before the second universal quantifier: the intermediate pair
// is not a game state. See the replacement below the source literal.
bool maybe_hole(const G&lo,const G&hi,M t){
    while(t){
        M old=t;
        for(M z=t;z;z&=z-1){
            int i=ix(z);M a=hi[i]&t;bool simp=true;
            for(M b=a;b;b&=b-1)if((a&~(b&-b))&~lo[ix(b)]){
                simp=false;break;
            }
            if(simp)t^=bit(i);
        }
        if(t==old)return true;
    }
    return false;
}
int h,d,b,X[16],depth,ci,cj;
G base;
vector<M> types,components;
vector<vector<int>> maps;
int allow[128][128];
long long sets_,search_,leaf_,hard_;
bool accept_prefix(int k){
    int z[16];
    for(auto &mp:maps){
        for(int i=0;i<k;++i)z[i]=mp[X[i]];
        sort(z,z+k);
        if(lexicographical_compare(z,z+k,X,X+k))return false;
    }
    return true;
}
void assign(G lo,G hi){
    ++search_;
    for(int i=0;i<h;++i){
        if(pop(lo[i])>d)return;
        if(pop(lo[i])==d){
            for(M t=hi[i]&~lo[i];t;t&=t-1)hi[ix(t)]&=~bit(i);
            hi[i]=lo[i];
        }
    }
    M all=bit(h)-1;
    for(int i=0;i<h;++i)
        if(!maybe_hole(lo,hi,all&~(lo[i]|bit(i))))return;
    int a=-1,c=-1,score=-1;
    for(int i=b+1;i<h;++i)for(M t=(hi[i]&~lo[i])&~(bit(i+1)-1);t;t&=t-1){
        int j=ix(t);
        int s=pop(lo[i])+pop(lo[j]);
        if(s>score){a=i;c=j;score=s;}
    }
    if(a<0){
        ++leaf_;
        if(p6(lo,h)||!trap(lo,lo,h,h,2,depth,ci,cj))return;
        ++hard_;cout<<"H";
        for(int i=0;i<h;++i)cout<<" "<<lo[i];
        cout<<"\n";
        return;
    }
    if(!trap(lo,hi,h,h,2,depth,ci,cj))return;
    G off=hi;off[a]^=bit(c);off[c]^=bit(a);
    assign(lo,off);
    edge(lo,a,c);assign(lo,hi);
}
void traces(int k,G g,int first){
    if(k==d){
        M covered=0;for(int i=0;i<d;++i)covered|=X[i];
        for(M c:components)if(!(c&covered))return;
        ++sets_;
        G lo=g,hi=g;
        for(int i=0;i<d;++i)for(int j=0;j<i;++j){
            int z=allow[X[i]][X[j]];
            if(z==2)edge(lo,b+1+i,b+1+j);
            if(z&2)edge(hi,b+1+i,b+1+j);
        }
        assign(lo,hi);
        return;
    }
    for(int j=first;j<(int)types.size();++j){
        M s=types[j];bool ok=true;
        for(M t=s;t;t&=t-1)if(pop(g[ix(t)])>=d){ok=false;break;}
        for(int i=0;i<k&&ok;++i)ok=allow[X[i]][s]!=0;
        if(!ok)continue;
        X[k]=s;
        if(!accept_prefix(k+1))continue;
        traces(k+1,add(g,b+1+k,s|bit(b)),j);
    }
}
void census(){
    M all=bit(b)-1;
    types.clear();components.clear();maps.clear();
    for(M rem=all;rem;){
        M s=rem&-rem,old=0;
        while(s!=old){old=s;for(M t=s;t;t&=t-1)s|=base[ix(t)];}
        components.push_back(s);rem&=~s;
    }
    vector<int> p(b);iota(p.begin(),p.end(),0);
    do{
        bool ok=true;
        for(int i=0;i<b&&ok;++i)for(int j=0;j<i;++j)
            if(((base[i]>>j)^(base[p[i]]>>p[j]))&1){ok=false;break;}
        if(!ok||is_sorted(p.begin(),p.end()))continue;
        vector<int> mp(all+1);
        for(M t=1;t<=all;++t)mp[t]=mp[t&(t-1)]|bit(p[ix(t)]);
        maps.push_back(mp);
    }while(next_permutation(p.begin(),p.end()));
    for(M s=0;s<=all;++s){
        if(1+pop(s)>d)continue;
        G g=add(base,b+1,s|bit(b));
        if(!p6(g,b+2)&&trap(g,g,b+2,b,1,depth,ci,cj))types.push_back(s);
    }
    for(M s:types)for(M t:types)if(s<=t){
        G g=add(add(base,b+1,s|bit(b)),b+2,t|bit(b));
        int a=0;
        for(int e=0;e<2;++e){
            if(e)edge(g,b+1,b+2);
            if(pop(g[b+1])<=d&&pop(g[b+2])<=d&&!p6(g,b+3)
                &&trap(g,g,b+3,b,1,depth,ci,cj))a|=1<<e;
        }
        allow[s][t]=allow[t][s]=a;
    }
    traces(0,base,0);
}
int main(int argc,char**argv){
    if(string(argv[1])=="root"){
        while(cin>>h){
            G g={};for(int i=0;i<h;++i)cin>>g[i];
            for(M s=1;s<bit(h);++s){
                int dm=1+pop(s);
                for(int i=0;i<h;++i)dm=max(dm,pop(g[i])+int((s>>i)&1));
                if(dm>22-h)continue;
                G t=add(add(g,h,s),h+1,bit(h));
                if(p6(t,h+2))continue;
                ci=cj=-1;bool live=trap(t,t,h+2,h,2,depth,ci,cj);
                cout<<s<<" "<<dm<<" "<<live<<" "<<depth<<" "<<ci<<" "<<cj<<"\n";
            }
        }
        return 0;
    }
    h=atoi(argv[1]);d=atoi(argv[2]);b=h-d-1;
    int num=0;
    while(cin>>base[0]){
        for(int i=1;i<b;++i)cin>>base[i];
        census();++num;
        cout<<"B "<<num<<" "<<sets_<<" "<<search_<<" "<<leaf_<<" "<<hard_<<endl;
    }
}
'''
src = src.replace('M a=T[i][j];\n            for(M t=L[i]', 'M a=all;\n            for(M t=L[i]')
src = src.replace('if(k==1)a=F[i][0];','if(k==1)a&=F[i][0];')
assert 'M a=all;\n            for(M t=L[i]' in src

atlas = nx.graph_atlas_g()
def maskgraph(g):
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
def graph(a):
    g=nx.Graph()
    g.add_nodes_from(range(len(a)))
    g.add_edges_from((i,j) for i in g for j in range(i) if a[i]>>j&1)
    return g
def possible_B(g):
    if all(nx.is_chordal(g.subgraph(c)) for c in nx.connected_components(g)):
        return False
    def path(p):
        return len(p)==6 or any(path(p+[j]) for j in g[p[-1]] if
             j not in p and not any(g.has_edge(j,i) for i in p[:-1]))
    return not any(path([i]) for i in g)

known = defaultdict(list)
def accept(a):
    G=graph(a)
    for _,H in known[len(a)]:
        if nx.is_isomorphic(G,H):return False
    known[len(a)].append((a,G))
    return True

for a in [
 (896,592,328,548,290,152,134,97,21,11),
 (1064,548,1042,529,268,259,1920,1856,240,202,197),
 (1792,1792,1184,656,1096,580,304,268,195,43,23),
 (3840,3264,2720,1680,2376,1348,562,270,177,77,43,23),
 (3080,2564,1282,769,1728,1728,2352,2352,204,58,53,195)
]:accept(a)
with tempfile.TemporaryDirectory(dir=".") as tmp:
    wd=Path(tmp).resolve()
    (wd/"search.cpp").write_text(src)
    exe=str(wd/"s")
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",
                    str(wd/"search.cpp"),"-o",exe],check=True)
    started=time.monotonic()
    for h,d in [(10,5),(11,5),(11,6),(12,5),(12,6),(12,7)]:
        b=h-d-1
        bs=[maskgraph(g) for g in atlas if len(g)==b and
            max(dict(g.degree()).values())<=d and possible_B(g)]
        inp="".join(" ".join(map(str,a))+"\n" for a in bs)
        budget=min(72,235-(time.monotonic()-started))
        if budget<1: break
        try:
            r=subprocess.run([exe,str(h),str(d)],input=inp.encode(),
                             capture_output=True,timeout=budget,check=True)
            out=r.stdout;status="complete"
        except subprocess.TimeoutExpired as e:
            out=e.stdout or b"";status="partial"
        last=None;before=len(known[h])
        for line in out.decode().splitlines():
            if line.startswith("B "):last=line
            if line.startswith("H "):
                a=tuple(map(int,line.split()[1:]))
                if len(a)==h:accept(a)
        print("h,internal Delta,base count,status; last base / multisets / "
              "search nodes / test leaves / hard presentations; new isoclasses:",
              h,d,len(bs),status,last,len(known[h])-before,flush=True)
    for h,group in sorted(known.items()):
        counts=Counter()
        for a,_ in group:
            inp=" ".join(map(str,(h,*a)))+"\n"
            r=subprocess.run([exe,"root"],input=inp,capture_output=True,text=True,check=True)
            live=[]
            for line in r.stdout.splitlines():
                s,dm,e,dep,i,j=map(int,line.split())
                for n in (22,23):
                    if dm<=n-h-1:counts[n,e]+=1
                if e:live.append((s,dm))
            if live:
                print("LIVE R adjacency; (trace,minimum host Delta):",a,live,flush=True)
        print("R order, distinct hard enumerated, (host order,evades) trace totals:",
              h,len(group),dict(counts),flush=True)
```
