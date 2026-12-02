```python
# Search for a small alphabet of four-edge seam modes. A sufficient
# certificate is a full column: the sector can choose its outgoing mode
# without knowing its predecessor's incoming mode.
import ctypes as ct
import itertools
import random
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from pysat.solvers import Solver

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;using B=uint8_t;using M=uint64_t;
U bit(int j){return 1u<<j;}
int lo(U a){return __builtin_ctz(a);}
int pc(U a){return __builtin_popcount(a);}
struct G{
    int n=0;B d[16]{},r[16][16]{};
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
vector<D> disks;
M inside[64][16][64];
extern "C" int init(){
    for(int q=0;q<16;++q){
        M s[6][64]{};
        for(int x=0;x<4096;++x)for(int j=0;j<6;++j)
            if(bit((x>>(2*j))&3)&q)s[j][x>>6]|=M(1)<<(x&63);
        for(int b=0;b<64;++b){
            inside[0][q][b]=~M(0);
            for(int z=1;z<64;++z)inside[z][q][b]=inside[z&(z-1)][q][b]&s[lo(z)][b];
        }
    }
    G o;o.n=6;
    for(int j=0;j<4;++j){
        o.add(0,2+j);o.add(1,2+(4-j)%4);
        for(int a:{2+(j+1)%4,0,2+(j+3)%4,1})o.add(2+j,a);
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
                    int ord[16];ord[0]=g.r[d][i];bool ok=true;
                    for(int side:{0,1}){
                        U prev=0;int last=ord[0];
                        for(int j=1;j<=4;++j){
                            int v=g.r[d][(i+(side?-s:s)*j+k)%k];
                            if(N[v]&prev)ok=false;
                            ord[4*side+j]=v;prev|=bit(last);last=v;
                        }
                    }
                    if(!ok)continue;
                    int m=9;for(int v=0;v<n;++v)if(v!=d && find(ord,ord+9,v)==ord+9)
                        ord[m++]=v;
                    assert(m==n-1);D disk{};disk.n=m;
                    for(int u=0;u<m;++u){
                        for(int v=0;v<m;++v)if(N[ord[u]]&bit(ord[v]))disk.ns[u]|=bit(v);
                        assert(pc(disk.ns[u])>=3);
                    }disks.push_back(disk);
                }
            }
            if(n<16)for(int v=0;v<n;++v)for(int i=0;i<g.d[v];++i)
                for(int j=i+2;j<g.d[v];++j)if(j-i!=g.d[v]-1){
                    G b=g.split(v,i,j);if(keys.insert(b.canon()).second)next.push_back(b);
                }
        }lev.swap(next);
    }
    assert(count==38970 && disks.size()==261712);return 2*disks.size();
}
const int P[2][4]={{0,2,1,3},{0,2,3,1}};
int img(int g,int q){int m=0;for(int c=0;c<4;++c)if(q&bit(c))m|=bit(P[g][c]);return m;}
struct Mode{
    int w[5],side;U leftcls[4]{},rightcls[2][4]{};
    vector<pair<int,int>> left,right[2];
    Mode(const char*x,int z):side(z){
        for(int j=0;j<5;++j)w[j]=x[j]-'0';
        assert(w[0]==0 && w[1]==1);
        int b=0;
        for(int j=1;j<=4;++j){
            leftcls[w[j]]|=bit(j);for(int g:{0,1})rightcls[g][P[g][w[j]]]|=bit(4+j);
            int base=bit(w[j-1]);if(j<4)base|=bit(w[j+1]);
            for(int q:{3,5,6,9,10,12})if((q&base)==base){
                if(z&bit(b))left.emplace_back(j,q);
                else for(int g:{0,1})right[g].emplace_back(4+j,img(g,q));
                ++b;
            }
        }assert(z>=0 && z<(1<<b));
    }
};
vector<Mode> modes;
extern "C" void resetm(){modes.clear();}
extern "C" void addm(const char*w,int z){modes.emplace_back(w,z);}
template<bool verify>bool entry(int id,int a,int b){
    auto &d=disks[id/2];auto &A=modes[a];auto &B_=modes[b];int g=id%2;
    U cls[4];for(int c=0;c<4;++c)cls[c]=A.leftcls[c]|B_.rightcls[g][c];cls[0]|=1;
    const M *bans[72];int k=0;
    auto demand=[&](int v,int q){
        U ns=d.ns[v];
        for(int c=0;c<4;++c)if(!(bit(c)&q) && (cls[c]&ns))return true;
        if(!(ns>>9))return false;
        bans[k++]=inside[ns>>9][q];return true;
    };
    for(auto [v,q]:A.left)if(!demand(v,q))return false;
    for(auto [v,q]:B_.right[g])if(!demand(v,q))return false;
    for(int v=9;v<d.n;++v)for(int q:{3,5,6,9,10,12})if(!demand(v,q))return false;
    assert(k<=72);int nx=1<<(2*(d.n-9));
    for(int i=0;64*i<nx;++i){
        M valid=nx<64?(M(1)<<nx)-1:~M(0);
        for(int z=0;valid && z<k;++z)valid&=~bans[z][i];
        if(valid){
            if(verify){
                int C[16]{},x=64*i+__builtin_ctzll(valid);
                for(int c=0;c<4;++c)for(U s=cls[c];s;s&=s-1)C[lo(s)]=c;
                for(int v=9;v<d.n;++v){C[v]=x&3;x>>=2;}
                U nb[16]{};
                for(int v=0;v<d.n;++v){
                    for(U s=d.ns[v];s;s&=s-1)nb[v]|=bit(C[lo(s)]);
                    if(v>=9)assert(pc(nb[v])>=3);
                }
                assert(C[0]==0 && (nb[0]&6)==6);
                for(int j=1;j<=4;++j)assert(C[j]==A.w[j] && C[4+j]==P[g][B_.w[j]]);
                for(auto [v,q]:A.left)assert(nb[v]&~U(q));
                for(auto [v,q]:B_.right[g])assert(nb[v]&~U(q));
            }
            return true;
        }
    }return false;
}
extern "C" void matrix(int id,B *out){
    int n=modes.size();
    for(int b=0;b<n;++b){
        bool can=entry<false>(id,b,b);
        for(int a=0;a<n;++a)*out++=can && (a==b || entry<false>(id,a,b));
    }
}
extern "C" int scan(int *core,int m,int *panel,int size,int *bad,int limit,int *hist){
    int total=size?size:2*disks.size(),fail=0;
    for(int i=0;i<total;++i){
        int id=size?panel[i]:i;bool ok=false;
        for(int j=0;j<m;++j){
            bool col=true;
            for(int k=0;k<m;++k)if(!entry<true>(id,core[k],core[j])){col=false;break;}
            if(col){++hist[(id%2)*m+j];ok=true;break;}
        }
        if(!ok){bad[fail++]=id;if(fail==limit)break;}
    }return fail;
}
'''
pairs=(3,5,6,9,10,12)
def basis(w):
    Q=[]
    for j in range(1,5):
        base=(1<<int(w[j-1])) | ((1<<int(w[j+1])) if j<4 else 0)
        Q.extend((j,q) for q in pairs if q&base==base)
    return Q

def candidates(level):
    out=[]
    for tail in itertools.product("0123",repeat=3):
        w="01"+"".join(tail)
        regular=all(w[j]!=w[j-2] for j in range(2,5))
        if not regular and level<3:continue
        Q=basis(w)
        for mask in range(1<<len(Q)):
            weight=mask.bit_count()
            if level==0 and (weight>1 or w[-1]=="0"):continue
            if level==1 and weight>2:continue
            if level>=2 and not regular and weight>1:continue
            out.append((w,mask))
    return sorted(out,key=lambda a:(a!=("01201",5),a[1].bit_count(),a[0],a[1]))

def arr(xs):
    return (ct.c_int*len(xs))(*xs)

def search(lib,N,level,hard,panel,deadline):
    pool=candidates(level);m=len(pool)
    lib.resetm()
    for w,z in pool:lib.addm(w.encode(),z)
    print("pool",level,"modes",m,"remembered hard sector-steps",len(hard),flush=True)
    s=Solver(name="g4")
    s.add_clause(list(range(1,m+1)))
    top=m
    def constrain(ident):
        nonlocal top
        table=(ct.c_ubyte*(m*m))()
        lib.matrix(ident,table)
        raw=bytes(table)
        groups={}
        for b in range(m):
            col=raw[b*m:(b+1)*m]
            if col[b]:groups.setdefault(col,[]).append(b+1)
        disj=[]
        for col,eligible in groups.items():
            top+=1
            disj.append(top)
            s.add_clause([-top]+eligible)
            for a,x in enumerate(col,1):
                if not x:s.add_clause([-top,-a])
        s.add_clause(disj)
    try:
        # Learn old hard cases lazily when the pool expands.
        known=set()
        buf=(ct.c_int*8)()
        for it in range(500):
            if time.monotonic()>deadline:return "budget"
            if not s.solve():
                print("full-column condition UNSAT on",len(known),
                      "sector-steps for this pool, not a graph rejection",flush=True)
                return "expand"
            selected=[v for v in s.get_model() if 1<=v<=m]
            # Inclusion-minimize the chosen alphabet under learned constraints.
            if len(selected)>2:
                excl=set(range(1,m+1))-set(selected)
                for a in list(selected):
                    if a in excl:continue
                    if s.solve(assumptions=[-x for x in excl|{a}]):
                        new={v for v in s.get_model() if 1<=v<=m}
                        excl=set(range(1,m+1))-new
                selected=sorted(set(range(1,m+1))-excl)
            core=[i-1 for i in selected]
            cc=arr(core)
            def scan(ids):
                hist=(ct.c_int*(2*len(core)))()
                k=lib.scan(cc,len(core),arr(ids),len(ids),buf,8,hist)
                return list(buf[:k]),list(hist)
            bad=scan(hard)[0] if hard else []
            if not bad:bad=scan(panel)[0]
            if not bad:
                bad,hist=scan([])
                if not bad:
                    assert sum(hist)==N
                    print("FULL-COLUMN CERTIFICATE", [pool[i] for i in core],
                          "sector-step count",N,"first full column counts by step",hist,
                          "learned sector-steps",len(known),flush=True)
                    return "solved"
            assert not known.intersection(bad)
            # Select different difficult sectors instead of loading all matrices.
            for ident in dict.fromkeys((bad[0],bad[-1])):
                constrain(ident);known.add(ident)
                if ident not in hard:hard.append(ident)
            if it in (0,10,40,120):
                print("iteration",it,"core size",len(core),"learned",len(known),flush=True)
        return "budget"
    finally:
        s.delete()

with tempfile.TemporaryDirectory(prefix="seam-column-") as tmp:
    path=Path(tmp)
    (path/"run.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-shared","-fPIC",
                    "run.cpp","-o","run.so"],cwd=path,check=True)
    lib=ct.CDLL(str(path/"run.so"))
    N=lib.init()
    rng=random.Random(140410)
    panel=rng.sample(range(N),16000)
    hard=[]
    deadline=time.monotonic()+210
    for level in range(4):
        status=search(lib,N,level,hard,panel,deadline)
        if status!="expand":break
    print("search outcome",status,flush=True)
```
