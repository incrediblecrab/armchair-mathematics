```python
from pathlib import Path
import subprocess, time

work = Path("faceguard_bv9r2u61").resolve()
assert (work / "spheres13.bin").is_file()
src = r'''
#define main generator_main
#include "gen.cpp"
#undef main
#include <array>
#include <cstdlib>

using U=unsigned;
using LL=long long;
int pc(U x){return __builtin_popcount(x);}
int bit(U x){assert(x);return __builtin_ctz(x);}
struct Stats {
    LL disks=0, masks=0, states=0, universal=0, rootUniversal=0, leaves=0;
    int peak=0, peakSphere=-1, peakHole=-1;
} stats;
LL binom[32][32];

struct Disk {
    int n=0,f=0,kmin=0,sphere=-1,hole=-1,localStates=0;
    U adj[L]{}, inc[L]{}, tri[32]{}, full=0, allv=0;
    vector<U> proved;
    Disk(const Map &g,int h,int index):n(g.n-1),kmin(16-n),sphere(index),hole(h) {
        int id[L], p=0;
        for(int i=0;i<g.n;i++) if(i!=h) id[i]=p++;
        for(int a=0;a<g.n;a++) if(a!=h)
        for(int b=0;b<g.n;b++) if(b!=h && g.rot[0][a][b]>=0) {
            adj[id[a]] |= 1u<<id[b];
            int c=g.rot[0][a][b];
            if(c!=h && a<b && a<c) {
                tri[f]=(1u<<id[a])|(1u<<id[b])|(1u<<id[c]);
                for(U t=tri[f];t;t&=t-1) inc[bit(t)]|=1u<<f;
                f++;
            }
        }
        assert(f==2*g.n-4-g.d[h]); full=(1u<<f)-1; allv=(1u<<n)-1;
    }
    U deficient(const U col[4]) const {
        U d=0;
        for(int v=0;v<n;v++){
            int seen=0; for(int c=0;c<4;c++) seen+=bool(adj[v]&col[c]);
            if(seen<min(3,pc(adj[v]))) d|=1u<<v;
        }
        return d;
    }
    struct Search {
        const Disk &g;
        U must,edges[L]{}, col[4]{}, ans[4]{}, bestD=0;
        int order[L]{}, complete[L]{}, penult[L]{}, best=100, trials=0;
        bool optimize;
        Search(const Disk &g,U B,U must,bool opt):g(g),must(must),optimize(opt) {
            auto clique=[&](U t){
                for(U z=t;z;z&=z-1){int v=bit(z);edges[v]|=t^(1u<<v);}
            };
            for(U z=B;z;z&=z-1) clique(g.tri[bit(z)]);
            for(U z=must;z;z&=z-1) {
                U a=g.adj[bit(z)]; if(pc(a)<=3) clique(a);
            }
            U used=0;
            for(int i=0;i<g.n;i++) {
                int mx=-1,v=-1;
                for(U z=g.allv^used;z;z&=z-1){
                    int w=bit(z), s=32*pc(edges[w]&used)+pc(edges[w]);
                    if(s>mx){mx=s;v=w;}
                }
                order[i]=v; used|=1u<<v;
                for(U z=must;z;z&=z-1){
                    int w=bit(z); U a=g.adj[w];
                    if(pc(a)>3 && ((a>>v)&1)) {
                        int left=pc(a&~used);
                        if(left==0) complete[i]|=1<<w;
                        if(left==1) penult[i]|=1<<w;
                    }
                }
            }
        }
        bool rec(int i,int colors) {
            if(i==g.n) {
                ++stats.leaves; ++trials;
                U d=g.deficient(col); assert(!(d&must));
                if(pc(d)<best) {best=pc(d);bestD=d;copy(col,col+4,ans);}
                return !optimize || best<=1 || trials>=48;
            }
            int v=order[i]; U b=1u<<v;
            for(int c=0;c<min(4,colors+1);c++) if(!(col[c]&edges[v])){
                col[c]|=b;
                bool ok=true;
                for(U z=complete[i]|penult[i];z;z&=z-1){
                    int w=bit(z); U a=g.adj[w];
                    int distinct=0; for(int j=0;j<4;j++) distinct+=bool(col[j]&a);
                    if(distinct<2+int((complete[i]>>w)&1)){ok=false;break;}
                }
                if(ok && rec(i+1,max(colors,c+1))) return true;
                col[c]^=b;
            }
            return false;
        }
        bool solve(){rec(0,0);return best!=100;}
    };
    void verify(U B,const U col[4],U d) const {
        int phi[48],seen[48]{},deg[48]{};
        fill(phi,phi+48,-1);
        for(int c=0;c<4;c++) for(U z=col[c];z;z&=z-1) {
            int v=bit(z); assert(v<n && phi[v]==-1); phi[v]=c;
        }
        for(int v=0;v<n;v++){
            assert(phi[v]>=0);
            for(U z=adj[v];z;z&=z-1){seen[v]|=1<<phi[bit(z)];++deg[v];}
            assert(bool(d&(1u<<v))==(pc(seen[v])<min(3,deg[v])));
        }
        int p=n;
        for(U z=B;z;z&=z-1,++p){
            U t=tri[bit(z)];
            for(U a=t;a;a&=a-1){seen[p]|=1<<phi[bit(a)];++deg[p];}
            assert(pc(seen[p])==3); phi[p]=bit(15^seen[p]);
            for(U a=t;a;a&=a-1){seen[bit(a)]|=1<<phi[p];++deg[bit(a)];}
        }
        for(int v=0;v<p;v++) assert(pc(seen[v])>=min(3,deg[v]));
    }
    void failure(U B) const {
        cout<<"CANDIDATE base="<<n<<" sphere="<<sphere<<" hole="<<hole<<" B="<<B<<endl;
        vector<vector<int>> a(n+pc(B));
        for(int v=0;v<n;v++) for(U t=adj[v];t;t&=t-1) a[v].push_back(bit(t));
        int p=n;
        for(U z=B;z;z&=z-1,++p) for(U t=tri[bit(z)];t;t&=t-1){
            a[p].push_back(bit(t)); a[bit(t)].push_back(p);
        }
        for(int v=0;v<(int)a.size();v++){cout<<v<<":";for(int w:a[v])cout<<" "<<w;cout<<endl;}
    }
    bool cover(U B) {
        if(pc(B)<kmin) return true;
        for(U p:proved) if(!(B&~p)) return true;
        ++localStates; ++stats.states;
        U d=0, col[4];
        Search strong(*this,B,allv,false);
        if(strong.solve()){
            copy(strong.ans,strong.ans+4,col);
            ++stats.universal; stats.rootUniversal+=(B==full);
        } else {
            U must=0;
            for(int v=0;v<n;v++) if(!(inc[v]&B)) must|=1u<<v;
            Search exact(*this,B,must,true);
            if(!exact.solve()){failure(B);return false;}
            d=exact.bestD; assert(d && !(d&must)); copy(exact.ans,exact.ans+4,col);
        }
        verify(B,col,d);
        // Any still-uncovered subset misses every incident face of some deficient vertex.
        vector<U> sub;
        for(U t=d;t;t&=t-1){
            U q=B&~inc[bit(t)]; assert(q!=B);
            if(pc(q)>=kmin) sub.push_back(q);
        }
        sort(sub.begin(),sub.end(),[](U a,U b){return pc(a)>pc(b);});
        for(U q:sub) if(!cover(q)) return false;
        proved.erase(remove_if(proved.begin(),proved.end(),[&](U p){return !(p&~B);}),proved.end());
        proved.push_back(B);
        return true;
    }
};
int main(int argc,char**argv){
    assert(argc==4);
    int base=atoi(argv[1]), lo=atoi(argv[2]), hi=atoi(argv[3]), n=base+1;
    for(int i=0;i<32;i++){
        binom[i][0]=binom[i][i]=1;
        for(int j=1;j<i;j++) binom[i][j]=binom[i-1][j-1]+binom[i-1][j];
    }
    ifstream in("spheres"+to_string(n)+".bin",ios::binary);
    int slen=7*n-12;
    in.seekg(0,ios::end); auto bytes=(long long)in.tellg(); assert(bytes>0 && bytes%(slen+2)==0);
    hi=min(hi,int(bytes/(slen+2))); in.seekg((long long)lo*(slen+2));
    for(int i=lo;i<hi;i++){
        int o=in.get(); o|=in.get()<<8;
        string s(slen,'\0'); in.read(&s[0],slen); assert(in);
        Map g=decode(n,s);
        for(U z=o;z;z&=z-1) {
            Disk disk(g,bit(z),i);
            if(disk.f<disk.kmin) continue;
            ++stats.disks; for(int k=disk.kmin;k<=disk.f;k++) stats.masks+=binom[disk.f][k];
            if(!disk.cover(disk.full)) return 3;
            if(disk.localStates>stats.peak){
                stats.peak=disk.localStates; stats.peakSphere=i; stats.peakHole=bit(z);
            }
        }
    }
    cout<<"PASS "<<base<<" "<<lo<<" "<<hi<<" "<<stats.disks<<" "<<stats.masks<<" "
        <<stats.states<<" "<<stats.rootUniversal<<" "<<stats.universal<<" "<<stats.leaves<<" "
        <<stats.peak<<" "<<stats.peakSphere<<" "<<stats.peakHole<<endl;
}
'''
(work / "cover.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17","cover.cpp","-o","cover"],cwd=work,check=True)
print("PASS base lo hi eligible_disks masks states root_universal universal_states leaves peak peak_sphere peak_hole",flush=True)
for base, hi in [(7,14),(8,50),(9,233),(10,1249),(11,300),(12,300)]:
    start=time.monotonic()
    p=subprocess.run([str(work/"cover"),str(base),"0",str(hi)],cwd=work,capture_output=True,text=True,timeout=80)
    print(p.stdout.strip(),p.stderr.strip(),f"seconds={time.monotonic()-start:.3f}",flush=True)
    if p.returncode: break
    with (work/"runs.txt").open("a") as out: out.write(p.stdout)
```
