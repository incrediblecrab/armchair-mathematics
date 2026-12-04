```python
from pathlib import Path
import subprocess
w = Path("ucomp-pe9egi9k")
assert (w/"p16").is_file(), "missing previous turn's parent records"
src = r'''
#define SKIP_MAIN
#include "gen.cc"
#include <vector>
#include <cstdint>
using V=uint32_t;
using F=uint64_t;
inline int pc(V a){return __builtin_popcount(a);}
inline int id(V a){return __builtin_ctz(a);}
inline V one(int i){return V(1)<<i;}
struct Clause{V d; F r;};
struct Stats{
    long long cores=0,universal=0,proper=0,minclauses=0,learned=0,nodes=0,
              strong=0,weak=0,closed=0,worst=0;
};
struct Core{
    int n,nf=0; V all, adj[20]{},face[34]{};
    F inc[20]{},allf; V side[20][20]{};
    vector<V> Ds;
    vector<Clause> cls;
    Stats& st;
    int order[20]{},col[20]{};
    V cc[4]{};
    Core(const T& t,int del,Stats& st):n(t.n-1),all(one(n)-1),st(st){
        auto ix=[del](int v){return v-(v>del);};
        for(int v=0;v<t.n;++v)if(v!=del){
            int a=ix(v);
            for(int j=0;j<t.d[v];++j){
                int b=t.r[v][j],c=t.r[v][(j+1)%t.d[v]];
                if(b!=del)adj[a]|=one(ix(b));
                if(v<b && v<c && b!=del && c!=del){
                    face[nf]=one(a)|one(ix(b))|one(ix(c));
                    for(V h=face[nf];h;h&=h-1)inc[id(h)]|=F(1)<<nf;
                    ++nf;
                }
            }
        }
        assert(nf==2*t.n-4-t.d[del]);allf=(F(1)<<nf)-1;
        for(int a=0;a<n;++a)assert(pc(adj[a])>=3);
    }
    V defects()const{
        V d=0;
        for(int v=0;v<n;++v){
            V a=adj[v];
            if(((cc[0]&a)!=0)+((cc[1]&a)!=0)+((cc[2]&a)!=0)+((cc[3]&a)!=0)<3)
                d|=one(v);
        }
        return d;
    }
    void getorder(const V* e,V targets,bool proper){
        V done=0;
        for(int i=0;i<n;++i){
            int best=-1,who=-1;
            for(V h=all^done;h;h&=h-1){
                int a=id(h),s=pc(e[a]&done)*128+pc(e[a])*2+
                    (!proper && (targets&one(a))!=0);
                if(s>best)best=s,who=a;
            }
            order[i]=who;done|=one(who);
        }
    }
    bool proper(int i,int used){
        if(i==n){
            ++st.proper;V d=defects();
            if(d==0){Ds.clear();Ds.push_back(0);return true;}
            for(V e:Ds)if((d&e)==e)return false;
            Ds.erase(remove_if(Ds.begin(),Ds.end(),[d](V e){return (d&e)==d;}),Ds.end());
            Ds.push_back(d);return false;
        }
        int v=order[i];V b=one(v);
        for(int k=0;k<min(4,used+1);++k)if(!(adj[v]&cc[k])){
            cc[k]|=b;
            bool stop=proper(i+1,max(used,k+1));
            cc[k]^=b;if(stop)return true;
        }
        return false;
    }
    // Exact 4-valued CSP. Edges in eq forbid equal colors. In a tested
    // neighborhood, the last color is constrained if only two have appeared.
    V eq[20]{},last[20][20]{},pen[20][20]{};
    int nl[20]{},np[20]{};
    bool color(int i,int used){
        if(i==n)return true;
        int v=order[i];V bit=one(v);int allow=(1<<min(used+1,4))-1;
        for(int k=0;k<4;++k)if(eq[v]&cc[k])allow&=~(1<<k);
        if(!allow)return false;
        for(int j=0;j<nl[i];++j){
            V a=last[i][j];int seen=0;
            for(int k=0;k<4;++k)if(cc[k]&a)seen|=1<<k;
            if(pc(seen)<2)return false;
            if(pc(seen)==2)allow&=~seen;
        }
        for(int j=0;j<np[i];++j){
            V a=pen[i][j];int seen=0;
            for(int k=0;k<4;++k)if(cc[k]&a)seen|=1<<k;
            if(!seen)return false;
            if(pc(seen)==1)allow&=~seen;
        }
        int preferred=allow;
        for(int k=0;k<4;++k)if(cc[k]&adj[v])preferred&=~(1<<k);
        for(int group:{preferred,allow^preferred})
            for(V h=group;h;h&=h-1){
                int k=id(h);cc[k]|=bit;col[v]=k;
                if(color(i+1,max(used,k+1)))return true;
                cc[k]^=bit;
            }
        return false;
    }
    bool solve(V targets,F m){
        memset(cc,0,sizeof(cc));memset(eq,0,sizeof(eq));
        memset(nl,0,sizeof(nl));memset(np,0,sizeof(np));
        auto clique=[&](V a){
            for(V h=a;h;h&=h-1)eq[id(h)]|=a^one(id(h));
        };
        for(F h=m;h;h&=h-1)clique(face[__builtin_ctzll(h)]);
        for(V h=targets;h;h&=h-1)if(pc(adj[id(h)])==3)clique(adj[id(h)]);
        getorder(eq,targets,false);
        for(V h=targets;h;h&=h-1){
            V a=adj[id(h)];if(pc(a)==3)continue;
            int k=n-1;while(!(a&one(order[k])))--k;
            last[k][nl[k]++]=a;
            do{--k;}while(!(a&one(order[k])));
            pen[k][np[k]++]=a;
        }
        bool ok=color(0,0);
        if(ok)assert(!(targets&defects()));
        return ok;
    }
    int paridx,del;
    void search(V u,V exclude,F m){
        ++st.nodes;
        // m is exactly the set of bounded triangles disjoint from u.
        // Closure adds precisely the vertices not covered by m. It never
        // changes m, and every fixed superset of u contains the closure.
        for(V h=all^u;h;h&=h-1)if(!(inc[id(h)]&m))u|=one(id(h));
        if(u&exclude){++st.closed;return;}
        V branch=0;
        for(auto q:cls)if(!(q.d&u) && !(q.r&m)){
            V b=q.d&~exclude;
            if(!b)return;
            if(!branch||pc(b)<pc(branch))branch=b;
        }
        if(!branch){
            if(solve(all,m))++st.strong;
            else{
                ++st.weak;
                if(!solve(u,m)){
                    printf("CORE UNSAT order=%d parent=%d deleted=%d U=%u marked=%llu\n",
                           n+1,paridx,del,u,(unsigned long long)m);
                    for(int i=0;i<n;++i)printf("adj[%d]=%u\n",i,adj[i]);
                    for(int i=0;i<nf;++i)printf("face[%d]=%u\n",i,face[i]);
                    fflush(stdout);exit(99);
                }
            }
            V d=defects();F r=0;
            for(int i=0;i<nf;++i){
                V a=face[i];int seen=0;
                for(int k=0;k<4;++k)seen+=!!(a&cc[k]);
                if(seen!=3)r|=F(1)<<i;
            }
            assert(!(d&u)&&!(r&m));cls.push_back({d,r});++st.learned;
            // Directly validate the constructed coloring on the enlarged
            // open neighborhoods, not only the solver's core constraints.
            int seen[20]{};
            for(int a=0;a<n;++a)for(int k=0;k<4;++k)if(adj[a]&cc[k])seen[a]|=1<<k;
            for(F h=m;h;h&=h-1){
                V f=face[__builtin_ctzll(h)];int missing=15;
                for(V a=f;a;a&=a-1)missing&=~(1<<col[id(a)]);
                assert(pc(missing)==1);
                for(V a=f;a;a&=a-1)seen[id(a)]|=missing;
            }
            for(int a=0;a<n;++a)assert(pc(seen[a])>=3);
            branch=d&~exclude;
        }
        for(V h=branch;h;h&=h-1){
            V b=h&-h;
            search(u|b,exclude,m&~inc[id(b)]);
            exclude|=b;
        }
    }
    void run(int p,int v){
        ++st.cores;paridx=p;del=v;
        getorder(adj,all,true);
        if(proper(0,0)){++st.universal;++st.minclauses;return;}
        assert(!Ds.empty());st.minclauses+=Ds.size();
        for(V d:Ds)cls.push_back({d,0});
        long long old=st.learned;
        search(0,0,allf);
        st.worst=max(st.worst,st.learned-old);
    }
};
int main(int argc,char**argv){
    int n=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);
    ifstream in("p"+to_string(n),ios::binary);assert(in);
    int size=7*n-12;in.seekg((long long)lo*size);
    string row(size,0);Stats st;
    auto t0=chrono::steady_clock::now();int p=lo;
    for(;p<hi&&in.read(row.data(),size);++p){
        auto t=T::unpack(row,n);t.check();
        for(int v=0;v<n;++v){Core c(t,v,st);c.run(p,v);}
    }
    printf("n=%d parent interval [%d,%d) cores=%lld universal-proper=%lld proper-leaves=%lld min-D=%lld learned=%lld strong=%lld weak=%lld master-nodes=%lld worst-learned=%lld seconds=%.3f\n",
       n,lo,p,st.cores,st.universal,st.proper,st.minclauses,st.learned,st.strong,
       st.weak,st.nodes,st.worst,chrono::duration<double>(chrono::steady_clock::now()-t0).count());
}
'''
(w/"audit.cc").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-march=native","audit.cc","-o","audit"],cwd=w,check=True)
subprocess.run(["./audit","16","0","300"],cwd=w,check=True,timeout=270)
```
