```python
# Certify blocks with a fixed anchor at each end and freely chosen internal
# seam modes. A +- or -+ block has length 2; a +++ block has length 3.
# Learn a new mode only from an actual coloring of a missing block.
import ctypes as ct
import itertools
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from pysat.solvers import Solver

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;using B=uint8_t;using M=uint64_t;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
U bit(int i){return 1u<<i;}
struct G{
    int n=0; B d[16]{},r[16][16]{};
    void add(int v,int a){r[v][d[v]++]=a;}
    int pos(int v,int a)const{for(int j=0;j<d[v];++j)if(r[v][j]==a)return j;abort();}
    void ins(int v,int j,int a){
        for(int k=d[v];k>j;--k)r[v][k]=r[v][k-1];r[v][j]=a;++d[v];
    }
    G split(int v,int i,int j)const{
        G b=*this;int w=b.n++,a=r[v][i],c=r[v][j];b.d[v]=0;
        for(int z=0;z<=i;++z)b.add(v,r[v][z]);b.add(v,w);
        for(int z=j;z<d[v];++z)b.add(v,r[v][z]);
        for(int z=i;z<=j;++z)b.add(w,r[v][z]);b.add(w,v);
        b.ins(a,pos(a,v),w);b.ins(c,pos(c,v)+1,w);
        for(int z=i+1;z<j;++z){int u=r[v][z];b.r[u][pos(u,v)]=w;}return b;
    }
    string rooted(int v,int j,int s)const{
        B ord[16]{},par[16]{},ix[16];fill(ix,ix+n,255);
        ord[0]=v;par[v]=r[v][j];ix[v]=0;int m=1;
        string out;out.reserve(7*n);
        for(int k=0;k<m;++k){
            int u=ord[k],i=pos(u,par[u]);out+=char(d[u]);
            for(int z=0;z<d[u];++z){
                int a=r[u][i];if(ix[a]==255){ix[a]=m;ord[m++]=a;par[a]=u;}
                out+=char(ix[a]);i+=s;if(i<0)i+=d[u];if(i==d[u])i=0;
            }
        }assert(m==n);return out;
    }
    string canon()const{
        int md=*min_element(d,d+n);assert(md<=5);M best=~M(0);string ans;
        for(int v=0;v<n;++v)if(d[v]==md)
            for(int j=0;j<md;++j)for(int s:{1,-1}){
                M w=0;int i=j;
                for(int k=0;k<md;++k){
                    w=w*32+d[r[v][i]];i+=s;if(i<0)i+=md;if(i==md)i=0;
                }if(w>best)continue;
                string t=rooted(v,j,s);
                if(w<best || ans.empty() || t<ans){best=w;ans=move(t);}
            }return ans;
    }
};
struct D{B n;uint16_t ns[16]{};};
vector<D> data_[6];M inside[64][16][64];
extern "C" void init(){
    for(int q=0;q<16;++q){
        M single[6][64]{};
        for(int x=0;x<4096;++x)for(int j=0;j<6;++j)
            if(q&bit((x>>(2*j))&3))single[j][x>>6]|=M(1)<<(x&63);
        for(int b=0;b<64;++b){
            inside[0][q][b]=~M(0);
            for(int s=1;s<64;++s)inside[s][q][b]=inside[s&(s-1)][q][b]&single[lo(s)][b];
        }
    }
    G o;o.n=6;
    for(int j=0;j<4;++j){
        o.add(0,2+j);o.add(1,2+(4-j)%4);
        for(int u:{2+(j+1)%4,0,2+(j+3)%4,1})o.add(2+j,u);
    }
    vector<G> lev={o};int count=0;
    for(int n=6;n<=16;++n){
        unordered_set<string> keys;vector<G> next;
        for(auto &g:lev){
            U N[16]{};int sum=0;++count;
            for(int v=0;v<n;++v){
                sum+=g.d[v];assert(g.d[v]>=4);
                for(int j=0;j<g.d[v];++j){
                    int a=g.r[v][j],b=g.r[v][(j+1)%g.d[v]];
                    assert(a!=v && !(N[v]&bit(a)));N[v]|=bit(a);
                    assert(g.r[a][(g.pos(a,b)+1)%g.d[a]]==v);
                }
            }assert(sum==6*n-12);
            for(int d=0;d<n;++d){
                int k=g.d[d];if(k<9)continue;
                for(int i=0;i<k;++i)for(int s:{1,-1}){
                    int l[6],r[6];l[0]=r[0]=g.r[d][i];U L=0,R=0;
                    for(int t=1;t<=5 && 2*t<k;++t){
                        int a=g.r[d][(i+t*s+k)%k],b=g.r[d][(i-t*s+k)%k];
                        if((N[a]&L)||(N[b]&R))break;
                        L|=bit(l[t-1]);R|=bit(r[t-1]);l[t]=a;r[t]=b;
                        if(t<4)continue;
                        vector<int> ord={l[0]};
                        for(int j=1;j<=t;++j)ord.push_back(l[j]);
                        for(int j=1;j<=t;++j)ord.push_back(r[j]);
                        for(int v=0;v<n;++v)if(v!=d && find(ord.begin(),ord.end(),v)==ord.end())
                            ord.push_back(v);
                        assert(int(ord.size())==n-1);
                        D disk{};disk.n=n-1;
                        for(int u=0;u<n-1;++u)for(int v=0;v<n-1;++v)
                            if(N[ord[u]]&bit(ord[v]))disk.ns[u]|=bit(v);
                        data_[t].push_back(disk);
                    }
                }
            }
            if(n<16)for(int v=0;v<n;++v)for(int i=0;i<g.d[v];++i)
                for(int j=i+2;j<g.d[v];++j)if(j-i!=g.d[v]-1){
                    G b=g.split(v,i,j);if(keys.insert(b.canon()).second)next.push_back(b);
                }
        }lev.swap(next);
    }
    assert(count==38970 && data_[4].size()==261712 && data_[5].size()==15058);
}
const int P[2][4]={{0,2,3,1},{0,3,1,2}};
int image(int g,int q){int m=0;for(int c=0;c<4;++c)if(q&bit(c))m|=bit(P[g][c]);return m;}
struct Mode{
    string w;int side;
    vector<pair<int,int>> left,right[2];
    Mode(string s,int z):w(s),side(z){
        int t=s.size()-1,i=0;
        for(int j=1;j<=t;++j){
            int mask=bit(w[j-1]-'0');if(j<t)mask|=bit(w[j+1]-'0');
            for(int q:{3,5,6,9,10,12})if((q&mask)==mask){
                if(z&bit(i))left.emplace_back(j,q);
                else for(int g:{0,1})right[g].emplace_back(t+j,image(g,q));
                ++i;
            }
        }assert(z>=0 && z<(1<<i));
    }
};
vector<Mode> modes;
extern "C" void startm(){modes.clear();}
extern "C" void addm(const char*w,int z){modes.emplace_back(w,z);}
extern "C" int getdisk(int t,int id,int *out){
    auto &d=data_[t][id/2];for(int v=0;v<d.n;++v)out[v]=d.ns[v];return d.n;
}
bool entry(int t,int id,int a,int b){
    auto &d=data_[t][id/2];auto &A=modes[a];auto &B_=modes[b];int g=id%2;
    int base=2*t+1,nf=d.n-base,nx=1<<(2*nf);assert(nf<=6);
    U cls[4]={1,0,0,0};int C[16]{};
    for(int j=1;j<=t;++j){
        C[j]=A.w[j]-'0';C[t+j]=P[g][B_.w[j]-'0'];
        cls[C[j]]|=bit(j);cls[C[t+j]]|=bit(t+j);
    }
    const M *bans[72];int k=0;
    auto demand=[&](int v,int q){
        U ns=d.ns[v];
        for(int c=0;c<4;++c)if(!(bit(c)&q) && (cls[c]&ns))return true;
        if(!(ns>>base))return false;
        bans[k++]=inside[ns>>base][q];return true;
    };
    for(auto [v,q]:A.left)if(!demand(v,q))return false;
    for(auto [v,q]:B_.right[g])if(!demand(v,q))return false;
    for(int v=base;v<d.n;++v)for(int q:{3,5,6,9,10,12})if(!demand(v,q))return false;
    assert(k<=72);
    for(int i=0;64*i<nx;++i){
        M valid=nx<64?(M(1)<<nx)-1:~M(0);
        for(int z=0;valid && z<k;++z)valid&=~bans[z][i];
        if(!valid)continue;
        int x=64*i+__builtin_ctzll(valid);
        for(int v=base;v<d.n;++v){C[v]=x&3;x>>=2;}
        U nb[16]{};
        for(int v=0;v<d.n;++v){
            for(U u=d.ns[v];u;u&=u-1)nb[v]|=bit(C[lo(u)]);
            if(v>=base)assert(pc(nb[v])>=3);
        }
        assert(C[0]==0 && (nb[0]&bit(1)) && (nb[0]&bit(P[g][1])));
        for(auto [v,q]:A.left)assert(nb[v]&~U(q));
        for(auto [v,q]:B_.right[g])assert(nb[v]&~U(q));
        return true;
    }return false;
}
extern "C" int seed(int t,int *out){
    vector<int> ids;mt19937 rng(t);
    for(int id=0;id<2*(int)data_[t].size();++id)
        if(!entry(t,id,0,0) || rng()%900==0)ids.push_back(id);
    shuffle(ids.begin(),ids.end(),rng);copy(ids.begin(),ids.end(),out);return ids.size();
}
struct E{M s;int id;};
using Min=vector<E>;
extern "C" int test(int t,int *ids,int count,int *bad){
    int m=modes.size();assert(m<=63);
    Min mins[2][2];int N=count?count:2*data_[t].size();
    for(int i=0;i<N;++i){
        int id=count?ids[i]:i,g=id%2;
        for(int back:{0,1}){
            M yes=0,no=0;
            auto has=[&](int j){
                M b=M(1)<<j;if(yes&b)return true;if(no&b)return false;
                if(entry(t,id,back?j:0,back?0:j)){yes|=b;return true;}no|=b;return false;
            };
            auto &v=mins[g][back];bool hit=false;
            for(auto e:v){
                M x=e.s;
                while(x && has(__builtin_ctzll(x)))x&=x-1;
                if(!x){hit=true;break;}
            }
            if(hit)continue;
            for(int j=0;j<m;++j)has(j);
            v.erase(remove_if(v.begin(),v.end(),[&](E e){return !(yes&~e.s);}),v.end());
            v.push_back({yes,id});
        }
    }
    for(int g:{0,1})for(auto x:mins[g][0])for(auto y:mins[1-g][1])if(!(x.s&y.s)){
        bad[0]=x.id;bad[1]=y.id;return 2;
    }
    for(int i=0;i<N;++i){
        int id=count?ids[i]:i;if(id%2)continue;
        M yes[64]{},no[64]{};
        for(auto x:mins[0][0])for(auto y:mins[0][1]){
            bool ok=false;
            for(M a=x.s;a && !ok;a&=a-1){
                int j=__builtin_ctzll(a);if(yes[j]&y.s){ok=true;break;}
                for(M b=y.s&~no[j];b && !ok;b&=b-1){
                    int k=__builtin_ctzll(b);M z=M(1)<<k;
                    if(entry(t,id,j,k)){yes[j]|=z;ok=true;}else no[j]|=z;
                }
            }
            if(!ok){bad[0]=x.id;bad[1]=id;bad[2]=y.id;return 3;}
        }
    }
    if(!count){
        cout<<"global minimal row/column signature counts:";
        for(int g:{0,1})for(int b:{0,1})cout<<" "<<mins[g][b].size();
        cout<<endl;
    }
    return 0;
}
'''
I=tuple(range(4))
P=((0,2,3,1),(0,3,1,2))
pairs=(3,5,6,9,10,12)
def basis(w):
    out=[]
    for j in range(1,len(w)):
        base=1<<w[j-1]
        if j+1<len(w):base|=1<<w[j+1]
        out.extend((j,q) for q in pairs if q&base==base)
    return out

def repair(lib,t,ids,modes):
    H=[I]
    disks=[]
    local=[]
    n=1+(len(ids)+1)*t
    def seam(i,j):return 0 if not j else 1+i*t+j-1
    for i,ident in enumerate(ids):
        H.append(tuple(H[-1][c] for c in P[ident%2]))
        raw=(ct.c_int*16)()
        k=lib.getdisk(t,ident,raw)
        ns=[[u for u in range(k) if raw[v]>>u&1] for v in range(k)]
        disks.append(ns)
        local.append([0]+[seam(i,j) for j in range(1,t+1)]
                     +[seam(i+1,j) for j in range(1,t+1)]
                     +list(range(n,n+k-(2*t+1))))
        n+=k-(2*t+1)
    glob=[set() for _ in range(n)]
    for ns,vs in zip(disks,local):
        for v,us in enumerate(ns):glob[vs[v]].update(vs[u] for u in us)
    def lit(v,c):return 1+4*v+c
    def escape(us,q):
        return [lit(u,c) for u in us for c in I if not q>>c&1]
    def boundary_clauses(i,mode):
        w,side=mode;g=H[i]
        cons=[[lit(seam(i,j),g[c])] for j,c in enumerate(w)]
        for b,(j,q) in enumerate(basis(w)):
            left=bool(side>>b&1)
            if left and i==len(ids) or not left and i==0:continue
            si=i if left else i-1
            v=j if left else t+j
            qq=sum(1<<g[c] for c in I if q>>c&1)
            cons.append(escape([local[si][u] for u in disks[si][v]],qq))
        return cons
    with Solver(name="g4") as s:
        for v in range(n):
            s.add_clause([lit(v,c) for c in I])
            for a,b in itertools.combinations(I,2):s.add_clause([-lit(v,a),-lit(v,b)])
        s.add_clause([lit(0,0)])
        ends={seam(i,j) for i in (0,len(ids)) for j in range(t+1)}
        for v,ns in enumerate(glob):
            if v not in ends:
                for q in pairs:s.add_clause(escape(ns,q))
        for i in (0,len(ids)):
            for cl in boundary_clauses(i,modes[0]):s.add_clause(cl)
        for i in range(1,len(ids)):s.add_clause([lit(seam(i,1),H[i][1])])
        if not s.solve():return None
        keep=[]
        aux=4*n
        for i in range(1,len(ids)):
            for mode in modes:
                aux+=1
                for cl in boundary_clauses(i,mode):s.add_clause([-aux]+cl)
                if s.solve(assumptions=keep+[aux]):
                    keep.append(aux)
                    break
            else:
                for j,c in enumerate(modes[0][0][2:],2):
                    a=lit(seam(i,j),H[i][c])
                    if s.solve(assumptions=keep+[a]):keep.append(a)
        assert s.solve(assumptions=keep)
        model=set(s.get_model())
        C=[next(c for c in I if lit(v,c) in model) for v in range(n)]
    assert all(len({C[u] for u in ns})>=3 for v,ns in enumerate(glob) if v not in ends)
    out=[]
    for i in range(1,len(ids)):
        inv=H[i].index
        w=tuple(inv(C[seam(i,j)]) for j in range(t+1))
        low=high=0
        for b,(j,q) in enumerate(basis(w)):
            L={inv(C[local[i][u]]) for u in disks[i][j]}
            R={inv(C[local[i-1][u]]) for u in disks[i-1][t+j]}
            if not any(not q>>c&1 for c in R):low|=1<<b
            if any(not q>>c&1 for c in L):high|=1<<b
        assert not low&~high
        if not any(ww==w and not low&~z and not z&~high for ww,z in modes+out):
            preferred=next((z for ww,z in modes if ww==w),0)
            out.append((w,low|(preferred&high)))
    assert out
    return out

def run(lib,t,deadline):
    lib.startm()
    modes=[]
    def add(mode):
        w,z=mode
        lib.addm(''.join(map(str,w)).encode(),z)
        modes.append(mode)
    add((tuple(map(int,"01201" if t==4 else "011001")),5 if t==4 else 1))
    buf=(ct.c_int*(2*(261712 if t==4 else 15058)))()
    count=lib.seed(t,buf)
    panel=list(buf[:count]);bad=(ct.c_int*3)()
    print("port edges",t,"initial panel size",count,flush=True)
    full=False
    for it in range(80):
        if time.monotonic()>deadline or len(modes)>61:
            print("budget stop; not globally certified",flush=True);return
        arr=(ct.c_int*len(panel))(*panel)
        k=lib.test(t,arr,0 if full else len(panel),bad)
        if not k:
            if full:
                print("ALL RINGS CERTIFIED",t,"modes",
                      [(''.join(map(str,w)),z) for w,z in modes],
                      "products (+,-),(-,+),(+,+,+)",flush=True)
                return
            full=True
            continue
        ids=list(bad[:k])
        print("missing", "global" if full else "panel", ids, end=" ",flush=True)
        for ident in ids:
            if ident not in panel:panel.insert(0,ident)
        full=False
        new=repair(lib,t,ids,modes)
        if new is None:
            print("open block impossible with its prescribed anchors and first colors;"
                  " not a ring rejection",flush=True)
            return
        print("new modes", [(''.join(map(str,w)),z) for w,z in new],flush=True)
        for mode in new:add(mode)

with tempfile.TemporaryDirectory(prefix="anchored-block-") as tmp:
    p=Path(tmp)
    (p/"lib.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-shared","-fPIC",
                    "lib.cpp","-o","lib.so"],cwd=p,check=True)
    lib=ct.CDLL(str(p/"lib.so"));lib.init()
    for t,budget in ((5,80),(4,125)):
        run(lib,t,time.monotonic()+budget)
```
