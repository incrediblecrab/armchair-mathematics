```python
from pathlib import Path
import shutil, subprocess, sys, time
from tempfile import mkdtemp

start = time.monotonic()
base = Path("/tmp/htlp__pfu77xj")
if not (base / "search.cpp").is_file():
    print("Previous kernel cache and solver source are not persistent in this runner.", flush=True)
else:
    work = Path(mkdtemp(prefix="htlp_cycle_"))
    print("Accelerated solver directory:", work, flush=True)
    for k in range(4, 25, 2):
        f = base / f"k{k}.bin"
        if f.is_file():
            (work / f.name).symlink_to(f)
    src = (base / "search.cpp").read_text()
    extra = r'''
struct CycleCert {
    int n,g;
    const array<Mask,N>& adj;
    array<Mask,N> domain{};
    Mask palette;
    long long nodes=0;
    Mask neighbors(Mask s)const{
        return ((s<<1)&palette)|(s>>(g-1))|(s>>1)|((s&1)<<(g-1));
    }
    bool extend(array<Mask,N>& d,Mask queue){
        if(++nodes>512)return false; // Fall back to the full LP, never reject a graph.
        while(queue){
            int v=bit(queue);queue&=queue-1;Mask allowed=neighbors(d[v]);
            for(Mask t=adj[v];t;t&=t-1){int u=bit(t);Mask a=d[u]&allowed;
                if(!a)return false;
                if(a!=d[u]){d[u]=a;queue|=1u<<u;}
            }
        }
        int j=-1,best=100;
        for(int i=0;i<n;++i){int c=__builtin_popcount(d[i]);
            if(c>1&&c<best){best=c;j=i;}}
        if(j==-1)return true;
        for(Mask t=d[j];t&&nodes<=512;t&=t-1){
            auto e=d;e[j]=t&-t;
            if(extend(e,1u<<j)){d=e;return true;}
        }
        return false;
    }
    bool certify(const vector<int>& cyc){
        palette=(1u<<g)-1;domain.fill(palette);
        Mask fixed=0;
        for(int i=0;i<g;++i){
            int v=cyc[i],u=cyc[(i+1)%g];
            if(!(adj[v]&(1u<<u))||(fixed&(1u<<v)))throw runtime_error("invalid odd cycle");
            fixed|=1u<<v;domain[v]=1u<<i;
        }
        if(!extend(domain,fixed))return false;
        array<Mask,N> fibers{};for(int v=0;v<n;++v){
            if(__builtin_popcount(domain[v])!=1)throw runtime_error("non-singleton image");
            fibers[bit(domain[v])]|=1u<<v;
        }
        array<int,N> cover{};
        for(int i=0;i<g;++i){
            Mask s=0;for(int h=0;h<g/2;++h)s|=fibers[(i+2*h)%g];
            for(Mask t=s;t;t&=t-1){int v=bit(t);
                if(adj[v]&s)throw runtime_error("not independent");++cover[v];}
        }
        for(int v=0;v<n;++v)if(cover[v]!=g/2)throw runtime_error("bad marginal");
        return true;
    }
};
LL cyclehits=0,ordinary=0;
Rat cycle_optimum(int n,const array<Mask,N>& adj){
    // A mapped odd cycle gives matching primal and dual LP certificates:
    // weight 1 on that cycle, and uniform independent-set translates lifted back.
    int depth[N],parent[N],queue[N],head=0,tail=1;fill(depth,depth+n,-1);
    depth[0]=0;parent[0]=-1;queue[0]=0;int x=-1,y=-1,minlevel=n;
    while(head<tail){
        int v=queue[head++];
        for(Mask t=adj[v];t;t&=t-1){int u=bit(t);
            if(depth[u]<0){depth[u]=depth[v]+1;parent[u]=v;queue[tail++]=u;}
            else if(depth[u]==depth[v]&&depth[u]<minlevel){x=v;y=u;minlevel=depth[u];}
        }
    }
    if(tail!=n)throw runtime_error("disconnected expansion");
    if(x<0){
        for(int v=0;v<n;++v)for(Mask t=adj[v];t;t&=t-1)
            if(!((depth[v]^depth[bit(t)])&1))throw runtime_error("invalid bipartition");
        return {2,1};
    }
    vector<int> cyc,rev;
    while(x!=y){cyc.push_back(x);rev.push_back(y);x=parent[x];y=parent[y];}
    cyc.push_back(x);cyc.insert(cyc.end(),rev.rbegin(),rev.rend());
    if(cyc.size()>5){
        for(int v=0;v<n;++v){
            Mask d=0;for(Mask t=adj[v];t;t&=t-1)d|=adj[bit(t)];
            d&=~(1u<<v);bool found=false;
            for(Mask t=d;t;t&=t-1){
                int a=bit(t);Mask bmask=adj[a]&d;if(!bmask)continue;
                int b=bit(bmask);cyc={v,bit(adj[v]&adj[a]),a,b,bit(adj[v]&adj[b])};
                found=true;break;
            }
            if(found)break;
        }
    }
    int g=cyc.size();
    if(g<5||!(g&1))throw runtime_error("unexpected cycle length");
    CycleCert cert{n,g,adj};if(cert.certify(cyc))return {g,g/2};
    return {0,1};
}
'''
    src = src.replace("void solve(int n,const VE& e){", extra + "\nvoid solve(int n,const VE& e){")
    src = src.replace("vector<Mask> sets;bk(co,0,full,0,sets);int alpha=0;",
        """auto easy=cycle_optimum(n,adj);
    if(easy.first){++hist[easy];++tested;++ordinal;++cyclehits;return;}
    ++ordinary;vector<Mask> sets;bk(co,0,full,0,sets);int alpha=0;""")
    src = src.replace("ordinal=tested=tight=0;hist.clear();",
                      "ordinal=tested=tight=cyclehits=ordinary=0;hist.clear();")
    src = src.replace('puts("");fflush(stdout);\n}\nextern "C"',
                      'printf(" cycleLP=%lld simplex=%lld\\n",cyclehits,ordinary);fflush(stdout);\n}\nextern "C"')
    src = src.replace("int (*plan)(int,const unsigned char*);", r'''
int (*plan)(int,const unsigned char*);
#if __has_include(<boost/graph/boyer_myrvold_planar_test.hpp>)
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
int planar_key(int n,const unsigned char* a){
    boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS> g(n);
    for(int i=0;i<3*n;i+=2)boost::add_edge(int(a[i]),int(a[i+1]),g);
    return boost::boyer_myrvold_planarity_test(g);
}
#else
int planar_key(int n,const unsigned char* a){return plan(n,a);}
#endif
''').replace("int ok=plan(n,", "int ok=planar_key(n,")
    (work / "search.cpp").write_text(src)
    shutil.copyfile(base / "driver.py", work / "driver.py")
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    "-shared", "-fPIC", str(work/"search.cpp"), "-o", str(work/"search.so")],
                   check=True)
    # Check that bypassing simplex gives exactly the previous non-tight LP histogram.
    def run(first,last,skip,seconds,echo=False):
        cmd = [sys.executable,str(work/"driver.py"),*map(str,(first,last,skip,seconds))]
        p = subprocess.run(cmd, check=True, stdout=subprocess.PIPE if echo else None, text=True)
        if echo:
            print(p.stdout,flush=True)
            return p.stdout
    check_output=run(15,15,0,25,True)
    check_line=next(s for s in check_output.splitlines() if s.startswith("EXHAUSTED n=15 "))
    got=dict(x.split(":") for x in check_line.split("histogram=")[1].split(" cycleLP=")[0].split())
    assert got=={"2/1":"911","11/5":"21","9/4":"256","7/3":"2211","12/5":"16",
                 "5/2":"14821","13/5":"24","8/3":"34"},got
    run(20,24,2090112,max(1,int(280-(time.monotonic()-start))))
```
