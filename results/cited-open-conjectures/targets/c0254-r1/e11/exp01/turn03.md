```python
from pathlib import Path
from subprocess import run
from functools import cache
from math import comb
from time import monotonic

start = monotonic()
work = next(p.parent for p in Path.cwd().glob("arm17-*/arms.txt")
            if (p.parent / "gen.cpp").is_file())
src = r'''
#define main generator_main
#include "gen.cpp"
#undef main
#include <sstream>
#ifdef __BMI2__
#include <immintrin.h>
#endif
using U=uint32_t;
constexpr U missing=~U(0);
U extract(U x,U s){
#ifdef __BMI2__
    return _pext_u32(x,s);
#else
    U z=0,j=1;
    while(s){U b=s&-s;if(x&b)z|=j;s-=b;j<<=1;}
    return z;
#endif
}
struct Triple{int verts;U repairs;};
struct Scan{
    const G& g;int n,p,lo,hi;
    vector<Edge> edges; int eid[N][N]{},ord[N],dep[N],lim[N],pnb[26];
    U tab[N][512],live=0;
    vector<array<U,4>> ans;
    Scan(const G& gg,const vector<Edge>& reps):g(gg),n(g.n),p(n-1),
        lo((n-3)/2),hi((n+3)/2),edges(g.edges()),ans(edges.size()){
        for(int i=0;i<(int)edges.size();++i){
            auto [u,v]=edges[i];eid[u][v]=eid[v][u]=i;
            pnb[i]=g.a[p];
            if(p==u)pnb[i]^=bit(v);
            if(p==v)pnb[i]^=bit(u);
            ans[i].fill(missing);
        }
        for(auto [u,v]:reps)live|=U(1)<<eid[u][v];
        vector<Triple> ts;
        for(int v=0;v<n;++v)for(int a=g.a[v];a;a&=a-1)
            for(int b=a&(a-1);b;b&=b-1){
                int x=low(a),y=low(b);
                ts.push_back({bit(x)|bit(v)|bit(y),
                              U(bit(eid[v][x])|bit(eid[v][y]))});
            }
        int assigned=0;
        for(int k=0;k<n;++k){
            int v=-1,score=-1;
            for(int i=0;i<n;++i)if(!(assigned&bit(i))&&(k||i==p)){
                int s=0;
                for(auto t:ts)if(t.verts&bit(i)){
                    int a=pop(t.verts&assigned);
                    s+=a==2?100:a;
                }
                if(s>score){score=s;v=i;}
            }
            ord[k]=v;int prev=assigned;assigned|=bit(v);
            vector<Triple> completed;int deps=0;
            for(auto t:ts)if((t.verts&bit(v))&&!(t.verts&~assigned)){
                t.verts&=prev;completed.push_back(t);deps|=t.verts;
            }
            dep[k]=deps;assert(pop(deps)<=9);lim[k]=bit(pop(deps))-1;
            fill(tab[k],tab[k]+lim[k]+1,live);
            for(auto t:completed){
                int pair=extract(t.verts,deps),free=lim[k]^pair;
                for(int s=free;;s=(s-1)&free){
                    tab[k][s|pair]&=t.repairs;
                    if(!s)break;
                }
            }
        }
        dfs(1,bit(p),live,1);
    }
    void dfs(int k,U m,U eligible,int blacks){
        eligible&=live;
        if(!eligible||blacks>hi||blacks+n-k<lo)return;
        if(k<n){
            int x=extract(m,dep[k]);
            dfs(k+1,m,eligible&tab[k][lim[k]^x],blacks);
            dfs(k+1,m|bit(ord[k]),eligible&tab[k][x],blacks+1);
            return;
        }
        // Every old monochromatic triple must lose one of its two edges.
        // Hence A-e already has monochromatic degree at most one everywhere.
        for(U es=eligible;es;es&=es-1){
            int i=low(es);auto [u,v]=edges[i];auto& row=ans[i];
            for(int h=0;h<=1;++h){
                int C=2*blacks-n+2*h-1;
                if(abs(C)>2)continue;
                U samebits=h?m:~m;
                bool su=samebits&bit(u),sv=samebits&bit(v);
                int rootdeg=int(su)+int(sv);
                if(rootdeg>1)continue;
                if(su&&(samebits&g.a[u]&~bit(v)))continue;
                if(sv&&(samebits&g.a[v]&~bit(u)))continue;
                bool portfree=!(pnb[i]&m)&&!(h&&(p==u||p==v));
                auto record=[&](int cap,bool capsame,int D){
                    if(abs(D)!=1)return;
                    bool flip=D==1;
                    int rootblack=h^int(flip);
                    if(rootdeg+rootblack>1)return;
                    U& slot=row[2*cap+rootblack];
                    if(slot!=missing)return;
                    U core=m|(U(h)<<n);
                    if(flip)core^=bit(n+1)-1;
                    slot=core|(U(capsame)<<(n+1));
                };
                // The old port is black before the optional global reversal.
                record(0,false,C-1);record(1,false,C+1);
                if(portfree)record(1,true,C-1);
            }
            if(find(row.begin(),row.end(),missing)==row.end())live&=~U(bit(i));
        }
    }
};
using Wide=unsigned __int128;
string decimal(Wide x){string s;do{s+=char('0'+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;}
int main(int argc,char** argv){
    bool audit=argc==2&&string(argv[1])=="audit";
    assert(audit||argc==4);int want=audit?0:stoi(argv[1]),skip=audit?0:stoi(argv[2]),
        take=audit?0:stoi(argv[3]),seen=0,done=0;
    string tag=to_string(want)+"_"+to_string(skip);
    ifstream in("arms.txt");assert(in);
    ofstream wit,holes;if(!audit){
        wit.open("witness_"+tag+".bin",ios::binary);holes.open("holes_"+tag+".txt");
        assert(wit&&holes);
    }
    set<string> keys[N];Wide mass[N]{};uint64_t orb[N]{},count[2][4]{};
    uint64_t fact[N];fact[0]=1;for(int i=1;i<N;++i)fact[i]=i*fact[i-1];
    string line;
    while(getline(in,line)){
        int n=stoi(line);
        if(!audit){if(n!=want)continue;if(seen++<skip)continue;if(done==take)break;}
        istringstream s(line);G g;s>>g.n;
        for(int i=0;i<n;++i)s>>g.a[i];
        int nr;s>>nr;vector<Edge> reps;
        for(int j=0;j<nr;++j){int x;s>>x;reps.emplace_back(x/n,x%n);}assert(s);
        if(audit){
            int reach=1;
            for(int i=0;i<n;++i){
                assert(!(g.a[i]&bit(i))&&pop(g.a[i])==3-(i==n-1));
                for(int j=0;j<n;++j)assert(bool(g.a[i]&bit(j))==bool(g.a[j]&bit(i)));
            }
            for(int i=0;i<n;++i)for(int v=0;v<n;++v)if(reach&bit(v))reach|=g.a[v];
            assert(reach==bit(n)-1);
            Canon aut(g,true);assert(keys[n].insert(aut.best).second);
            assert(reps==aut.reps()&&fact[n]%aut.labs.size()==0);
            mass[n]+=fact[n]/aut.labs.size();orb[n]+=reps.size();
        }else{
            Scan scan(g,reps);
            for(auto [u,v]:reps){
                auto row=scan.ans[scan.eid[u][v]];
                wit.write(reinterpret_cast<const char*>(row.data()),4*sizeof(U));
                for(int cap=0;cap<2;++cap){
                    int f=(row[2*cap]!=missing)+2*(row[2*cap+1]!=missing);
                    ++count[cap][f];
                    if(!f){holes<<n<<" "<<skip+done<<" "<<u<<" "<<v<<" "<<cap;
                        for(int i=0;i<n;++i)holes<<" "<<g.a[i];holes<<"\n";}
                }
            }
            ++done;
        }
    }
    if(audit){
        for(int n=5;n<N;n+=2)cout<<n<<" "<<keys[n].size()<<" "<<orb[n]<<" "<<decimal(mass[n])<<"\n";
    }else{
        assert(wit.good()&&holes.good());
        cout<<want<<" "<<skip<<" "<<done;
        for(auto& c:count)for(int i:{1,2,3,0})cout<<" "<<c[i];
        cout<<"\n";
    }
}
'''
(work/"scan.cpp").write_text(src)
run(["c++","-O3","-march=native","-std=c++17","scan.cpp","-o","scan"],
    cwd=work,check=True)
def scan(*args, timeout=100):
    return run([str((work/"scan").resolve()),*map(str,args)], cwd=work,
               capture_output=True,text=True,check=True,timeout=timeout).stdout.strip()

@cache
def labeled(h):
    if not any(h): return 1
    d=max(i+1 for i,c in enumerate(h) if c)
    a=list(h); a[d-1]-=1
    total=0
    for z in range(min(d,a[2])+1):
        for y in range(min(d-z,a[1])+1):
            x=d-y-z
            if x<=a[0]:
                total+=comb(a[2],z)*comb(a[1],y)*comb(a[0],x)*labeled(
                    (a[0]-x+y,a[1]-y+z,a[2]-z))
    return total

@cache
def rooted_connected(n):
    return labeled((0,1,n-1))-sum(comb(n-1,k-1)*rooted_connected(k)*labeled((0,0,n-k))
                                  for k in range(1,n))

audit=scan("audit")
sizes={}
print("Canonical uniqueness, edge orbits, and exact labeled mass:",flush=True)
for line in audit.splitlines():
    n,num,o,m=map(int,line.split())
    assert m==n*rooted_connected(n)
    sizes[n]=num
    print(line,flush=True)
assert 22436715724559136000-3989971650849584384==2**64

print("order skip arms | L: white-only black-only both neither | R: same columns",flush=True)
chunk=4096
last_time=0
for n,total in sizes.items():
    for skip in range(0,total,chunk):
        if monotonic()-start+max(8,2*last_time)>260:
            print("Resume at",n,skip,flush=True)
            break
        t=monotonic()
        result=scan(n,skip,min(chunk,total-skip))
        vals=list(map(int,result.split()))
        assert vals[:3]==[n,skip,min(chunk,total-skip)] and sum(vals[3:7])==sum(vals[7:])
        (work/f"result_{n}_{skip}.txt").write_text(result+"\n")
        last_time=monotonic()-t
        print(result, f"({last_time:.2f}s)",flush=True)
    else:
        continue
    break
```
