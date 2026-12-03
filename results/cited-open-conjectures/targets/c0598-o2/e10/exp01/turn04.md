```python
from pathlib import Path
from itertools import permutations
import subprocess, tempfile
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="p6-critical-"))
src = work / "critical.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using G=vector<int>;
int pc(int m){return __builtin_popcount((unsigned)m);}
int lo(int m){return __builtin_ctz((unsigned)m);}
void edge(G&g,int a,int b){g[a]|=1<<b;g[b]|=1<<a;}
bool path(const G&g,int u,int allowed,int left){
    int nb=g[u]&allowed;
    if(left==1)return nb;
    for(int z=nb;z;z&=z-1)
        if(path(g,lo(z),allowed&~g[u],left-1))return true;
    return false;
}
bool p6(const G&g){
    int f=(1<<g.size())-1;
    for(int u=0;u<(int)g.size();++u)if(path(g,u,f^(1<<u),5))return true;
    return false;
}
int expand(const G&g,int m){
    int z=m;for(int u=m;u;u&=u-1)z|=g[lo(u)];return z;
}
bool copwin(const G&g){
    int m=(1<<g.size())-1;
    while(pc(m)>1){
        bool fold=false;
        for(int z=m;z&&!fold;z&=z-1){
            int u=lo(z), nu=(g[u]|1<<u)&m;
            for(int w=m^(1<<u);w;w&=w-1)
                if(!(nu&~(g[lo(w)]|1<<lo(w)))){
                    m^=1<<u;fold=true;break;
                }
        }
        if(!fold)return false;
    }
    return true;
}
G makeg(const G&c,const vector<int>&M,int e){
    int n=c.size(),t=M.size(),x=n+t;
    G g=c;g.resize(x+2);edge(g,x,x+1);
    for(int i=0,k=0;i<t;++i){
        edge(g,x,n+i);
        for(int z=M[i];z;z&=z-1)edge(g,n+i,lo(z));
        for(int j=i+1;j<t;++j,++k)if(e>>k&1)edge(g,n+i,n+j);
    }
    return g;
}
bool cap(const G&g){for(int z:g)if(pc(z)>6)return false;return true;}
bool exitgame(const G&g,int n,int t){
    // Greatest safe-state fixed point; reaching T safely is an absorbing win.
    int p=g.size(),x=n+t,C=(1<<n)-1,T=((1<<t)-1)<<n;
    vector<int>P(p),R(p*p),K(p*p),L(p*p),F(p*p);
    for(int i=0;i<p;++i)P[i]=g[i]|1<<i;
    for(int a=0;a<p;++a)for(int b=0;b<p;++b)
        R[a*p+b]=(C|T)&~(P[a]|P[b]);
    while(R[x*p+x]&C){
        for(int k=0;k<p*p;++k)K[k]=expand(g,R[k]);
        for(int a=0;a<p;++a)for(int b=0;b<p;++b){
            int m=C;for(int z=P[a];z&&m;z&=z-1)m&=K[lo(z)*p+b];
            L[a*p+b]=m;
        }
        for(int a=0;a<p;++a)for(int b=0;b<p;++b){
            int k=a*p+b,m=R[k]&C;
            for(int z=P[b];z&&m;z&=z-1)m&=L[a*p+lo(z)];
            F[k]=m|(R[k]&T);
        }
        if(F==R)return true;
        F.swap(R);
    }
    return false;
}
struct Search{
    G c;int n,t,full;
    vector<int> opts,M,d;
    vector<vector<int>> maps,pairOK;
    vector<vector<pair<int,int>>> qb;
    array<long long,8> count{};
    vector<array<int,7>> examples;
    Search(G g,int T,const vector<vector<int>>&autos):c(g),n(g.size()),t(T),
        full((1<<n)-1),d(n),maps(autos),pairOK(1<<n,vector<int>(1<<n)),qb(1<<n){
        for(int u=0;u<n;++u)d[u]=pc(c[u]);
        for(int s=1;s<full;++s){
            if(pc(s)<2||pc(s)>5)continue;
            G h=makeg(c,{s},0);if(!cap(h)||p6(h))continue;
            for(int rest=full^s;rest;){
                int q=rest&-rest;
                for(;;){int y=expand(c,q)&rest;if(q==y)break;q=y;}
                rest^=q;int b=0;
                for(int z=s;z;z&=z-1){
                    int u=lo(z);
                    assert(!(c[u]&q)||(c[u]&q)==q);
                    if(c[u]&q)b|=1<<u;
                }
                assert(b&&pc(q)<=5);
                bool ok=true;
                for(int z=b;z;z&=z-1)
                    if(!(b&~(c[lo(z)]|1<<lo(z))))ok=false;
                if(ok)qb[s].push_back({q,b});
            }
            if(!qb[s].empty())opts.push_back(s);
        }
        for(int s:opts)for(int u:opts)if(u>=s){
            int f=0;for(int e=0;e<2;++e){
                G h=makeg(c,{s,u},e);
                if(cap(h)&&!p6(h))f|=1<<e;
            }
            pairOK[s][u]=pairOK[u][s]=f;
        }
    }
    bool canonicalM(){
        vector<int>w(t);
        for(auto&f:maps){
            for(int i=0;i<t;++i)w[i]=f[M[i]];
            sort(w.begin(),w.end());if(w<M)return false;
        }
        return true;
    }
    bool replies(const G&h,bool capacity){
        for(int i=0;i<t;++i){
            bool found=false;
            for(auto [q,b]:qb[M[i]]){
                if(capacity){
                    int rem=0;for(int z=q;z;z&=z-1)rem+=6-pc(h[lo(z)]);
                    if(rem<2)continue;
                }
                for(int z=q;z&&!found;z&=z-1){
                    int r=lo(z);bool good=true;
                    for(int y=b;y&&good;y&=y-1){
                        int a=lo(y);good=false;
                        for(int j=0;j<t&&!good;++j)
                            if((M[j]>>r&1)&&!(M[j]>>a&1)&&!(h[n+i]>>(n+j)&1))
                                good=true;
                    }
                    found=good;
                }
            }
            if(!found)return false;
        }
        return true;
    }
    bool exits(const G&h){
        int x=n+t,v=x+1;
        vector<int> masks;
        int available=0;for(int u=0;u<x;++u)if(pc(h[u])<6)available|=1<<u;
        for(int m=available;m;m=(m-1)&available){
            if(pc(m)>5||!(m&full))continue;
            G g=h;g.push_back(0);edge(g,v,v+1);
            for(int z=m;z;z&=z-1)edge(g,v+1,lo(z));
            if(!p6(g))masks.push_back(m);
        }
        int spare2=0;for(int u=0;u<x;++u)if(pc(h[u])<=4)spare2|=1<<u;
        int witnessed=0;
        for(int a=0;a<(int)masks.size();++a)for(int b=a;b<(int)masks.size();++b){
            int s=masks[a],u=masks[b];if(s&u&~spare2)continue;
            int possible=0;
            for(int i=0;i<t;++i){
                if((witnessed>>i&1)||((s|u)>>(n+i)&1))continue;
                // The old exit test allows any Q, even if a different Q
                // supplied the two replies. Check all components here.
                for(int rest=full^M[i];rest;){
                    int q=rest&-rest;
                    for(;;){int y=expand(c,q)&rest;if(q==y)break;q=y;}
                    rest^=q;if((s&q)&&(u&q)){possible|=1<<i;break;}
                }
            }
            if(!possible)continue;
            G g=h;g.resize(v+3);edge(g,v,v+1);edge(g,v,v+2);
            for(int z=s;z;z&=z-1)edge(g,v+1,lo(z));
            for(int z=u;z;z&=z-1)edge(g,v+2,lo(z));
            if(!p6(g))witnessed|=possible;
            if(witnessed==(1<<t)-1)return true;
        }
        return false;
    }
    void leaf(){
        int mandatory=0,optional=0;
        for(int i=0,k=0;i<t;++i)for(int j=i+1;j<t;++j,++k){
            int f=pairOK[M[i]][M[j]];
            if(f==2)mandatory|=1<<k;else if(f==3)optional|=1<<k;
        }
        G lower=makeg(c,M,mandatory);
        if(!cap(lower)||!replies(lower,false)||!canonicalM())return;
        ++count[0];
        // Report the same-Q spare-degree condition separately; do not rely
        // on it as a pruning assumption.
        count[1]+=replies(lower,true);
        if(!exitgame(lower,n,t))return;
        ++count[2];
        vector<vector<int>> perms;
        vector<int> pi(t);for(int i=0;i<t;++i)pi[i]=i;
        int id[5][5]={};
        for(int i=0,k=0;i<t;++i)for(int j=i+1;j<t;++j)id[i][j]=id[j][i]=k++;
        do{
            bool ok=false;
            for(auto&f:maps){
                bool match=true;for(int i=0;i<t;++i)if(f[M[i]]!=M[pi[i]]){match=false;break;}
                if(match){ok=true;break;}
            }
            if(ok){vector<int>w;for(int i=0;i<t;++i)for(int j=i+1;j<t;++j)
                w.push_back(id[pi[i]][pi[j]]);perms.push_back(w);}
        }while(next_permutation(pi.begin(),pi.end()));
        vector<char>seen(1<<(t*(t-1)/2));
        for(int sub=optional;;sub=(sub-1)&optional){
            int e=mandatory|sub;
            if(!seen[e]){
                for(auto&f:perms){int k=0;for(int z=e;z;z&=z-1)k|=1<<f[lo(z)];seen[k]=1;}
                G h=makeg(c,M,e);
                if(cap(h)&&!p6(h)&&replies(h,false)){
                    ++count[3];
                    if(e==mandatory||exitgame(h,n,t)){
                        ++count[4];count[5]+=replies(h,true);
                        if(exits(h)){
                            ++count[6];
                            if(examples.size()<2){
                                array<int,7>w{};w[0]=e;for(int i=0;i<t;++i)w[i+1]=M[i];
                                examples.push_back(w);
                            }
                        }
                    }
                }
            }
            if(!sub)break;
        }
    }
    void rec(int start){
        if((int)M.size()==t){leaf();return;}
        for(int k=start;k<(int)opts.size();++k){
            int s=opts[k];bool ok=true;
            for(int u:M)if(!pairOK[u][s]){ok=false;break;}
            if(!ok)continue;
            for(int z=s;z;z&=z-1)if(d[lo(z)]>=6){ok=false;break;}
            if(!ok)continue;
            for(int z=s;z;z&=z-1)++d[lo(z)];
            M.push_back(s);rec(k);M.pop_back();
            for(int z=s;z;z&=z-1)--d[lo(z)];
        }
    }
};
int main(){
    map<pair<int,int>,array<long long,8>> total;
    int n,na,tmax;string code;
    while(cin>>n>>na>>tmax>>code){
        G g(n);for(int&z:g)cin>>z;
        vector<vector<int>>autos(na,vector<int>(1<<n));
        for(auto&f:autos){
            vector<int> pi(n);for(int&z:pi)cin>>z;
            for(int m=1;m<(1<<n);++m)f[m]=f[m&(m-1)]|1<<pi[lo(m)];
        }
        if(copwin(g)||p6(g))continue;
        for(int t=3;t<=tmax;++t){
            Search s(g,t,autos);s.rec(0);
            auto&v=total[{n,t}];for(int k=0;k<8;++k)v[k]+=s.count[k];
            for(auto w:s.examples){
                cout<<"exit survivor "<<code<<" t="<<t<<" E="<<w[0]<<" M:";
                for(int i=1;i<=t;++i)cout<<" "<<w[i];cout<<"\n";
            }
        }
    }
    for(auto&[key,vals]:total){
        cout<<"C,t "<<key.first<<" "<<key.second<<" :";
        for(int k=0;k<7;++k)cout<<" "<<vals[k];cout<<"\n";
    }
}
''')
exe = work / "critical"
subprocess.run(["g++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
atlas = nx.graph_atlas_g()
lines=[]
for F in atlas:
    n=len(F)
    if not 4<=n<=7 or not nx.is_connected(F) or nx.is_chordal(F): continue
    gc=nx.to_graph6_bytes(F,header=False).strip().decode()
    autos=list(nx.algorithms.isomorphism.GraphMatcher(F,F).isomorphisms_iter())
    lines.append(f"{n} {len(autos)} {5 if n<=6 else 3} {gc}")
    lines.append(" ".join(str(sum(1<<v for v in F[u])) for u in range(n)))
    lines.extend(" ".join(str(f[u]) for u in range(n)) for f in autos)
data="\n".join(lines)+"\n"
print("columns: mask orbits passing pair restrictions and replies; same-Q spare capacity; relaxed safe-exit survivors; legal E orbits among relaxed survivors; actual safe-exit survivors; those with same-Q capacity; actual survivors passing old two-exit test")
print(subprocess.run([str(exe)],input=data,text=True,capture_output=True,check=True,timeout=240).stdout)
print("workspace",work)
```
