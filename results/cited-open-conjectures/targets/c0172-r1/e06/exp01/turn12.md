```python
# Count vertex deletions with multiplicity rather than assuming that a
# previously reported disk count used the same convention.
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
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;using B=uint8_t;using M=uint64_t;
U bit(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
struct G{
    int n=0;B d[16]{},r[16][16]{};U N[16]{};
    void add(int v,int a){r[v][d[v]++]=a;}
    int pos(int v,int a)const{for(int j=0;j<d[v];++j)if(r[v][j]==a)return j;abort();}
    void ins(int v,int j,int a){
        for(int k=d[v];k>j;--k)r[v][k]=r[v][k-1];r[v][j]=a;++d[v];
    }
    void check(){
        int sum=0;
        for(int v=0;v<n;++v){
            N[v]=0;sum+=d[v];assert(d[v]>=4);
            for(int j=0;j<d[v];++j){
                int a=r[v][j],b=r[v][(j+1)%d[v]];
                assert(a<n && a!=v && !(N[v]&bit(a)));N[v]|=bit(a);
                assert(r[a][(pos(a,b)+1)%d[a]]==v);
            }
        }assert(sum==6*n-12);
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
struct Short{
    U cls[4]{},neq[16]{},end[16][16]{};
    int ord[16],ne[16]{},k=0;
    U seen(U ns)const{
        return (!!(ns&cls[0]))|((!!(ns&cls[1]))<<1)
            |((!!(ns&cls[2]))<<2)|((!!(ns&cls[3]))<<3);
    }
    bool rec(int i){
        if(i==k)return true;
        int v=ord[i];U allow=15&~seen(neq[v]);
        for(int j=0;allow && j<ne[v];++j){
            U m=seen(end[v][j]);if(pc(m)<2)return false;if(pc(m)==2)allow&=~m;
        }
        for(int j=0;j<4;++j){
            int c=(v+j+i)&3;if(!(allow&bit(c)))continue;
            cls[c]|=bit(v);if(rec(i+1))return true;cls[c]^=bit(v);
        }return false;
    }
    bool run(const G &g,int d,int h,int a,int b,int*C){
        cls[0]=bit(h);cls[1]=bit(a);cls[2]=bit(b);
        U disk=(bit(g.n)-1)&~bit(d);
        U free=disk&~(cls[0]|cls[1]|cls[2]),big[16];int nb=0;
        for(U us=disk;us;us&=us-1){
            U ns=g.N[lo(us)]&disk;assert(pc(ns)>=3);
            int pin=pc(seen(ns));if(pin+pc(free&ns)<3)return false;
            if(pin>=3)continue;
            if(pc(ns)==3){
                for(U q=ns;q;q&=q-1)neq[lo(q)]|=ns&~bit(lo(q));
            }else big[nb++]=ns;
        }
        for(U rem=free;rem;){
            int best=-1,score=-1;
            for(U q=rem;q;q&=q-1){
                int v=lo(q),z=3*pc(neq[v]&~rem)+pc(neq[v]);
                if(z>score){best=v;score=z;}
            }
            ord[k++]=best;rem^=bit(best);
        }
        for(int j=0;j<nb;++j){
            int i=k-1;while(i>=0 && !(big[j]&bit(ord[i])))--i;
            assert(i>=0);int v=ord[i];end[v][ne[v]++]=big[j];
        }
        if(!rec(0))return false;
        for(int v=0;v<g.n;++v){
            U m=seen(bit(v));assert(pc(m)==int(v!=d));C[v]=m?lo(m):-1;
        }
        assert(C[h]==0 && C[a]==1 && C[b]==2);
        for(int v=0;v<g.n;++v)if(v!=d){
            U m=0;for(int j=0;j<g.d[v];++j){int u=g.r[v][j];if(u!=d)m|=bit(C[u]);}
            assert(pc(m)>=3);
        }return true;
    }
};
struct Disk{B n;uint16_t ns[16]{};};vector<Disk> disks;
M inside[16][16][4];
extern "C" int init(){
    for(int q=0;q<16;++q){
        M s[4][4]{};
        for(int x=0;x<256;++x)for(int j=0;j<4;++j)
            if(bit((x>>(2*j))&3)&q)s[j][x>>6]|=M(1)<<(x&63);
        for(int b=0;b<4;++b){
            inside[0][q][b]=~M(0);
            for(int z=1;z<16;++z)inside[z][q][b]=inside[z&(z-1)][q][b]&s[lo(z)][b];
        }
    }
    G o;o.n=6;
    for(int j=0;j<4;++j){
        o.add(0,2+j);o.add(1,2+(4-j)%4);
        for(int a:{2+(j+1)%4,0,2+(j+3)%4,1})o.add(2+j,a);
    }
    vector<G> lev={o};long long count=0,nd=0,total=0,wits=0,missing=0;
    int expected[]={1,1,2,4,10,25,87,313,1357,6244,30926};
    for(int n=6;n<=16;++n){
        assert(lev.size()==size_t(expected[n-6]));
        unordered_set<string> keys;vector<G> next;
        for(auto &g:lev){
            g.check();++count;
            for(int d=0;d<n;++d){
                ++nd;int k=g.d[d];U todo=bit(k)-1;total+=2*k;
                while(todo){
                    int j=lo(todo),C[16];
                    Short solver;auto at=[&](int i){return g.r[d][(i+k)%k];};
                    if(!solver.run(g,d,at(j),at(j+1),at(j-1),C)){
                        missing+=2;todo^=bit(j);continue;
                    }
                    ++wits;
                    for(int i=0;i<k;++i)
                        if(pc(bit(C[at(i)])|bit(C[at(i+1)])|bit(C[at(i-1)]))==3)todo&=~bit(i);
                    assert(!(todo&bit(j)));
                }
                if(k<11)continue;
                for(int i=0;i<k;++i)for(int s:{1,-1}){
                    int ord[16];ord[0]=g.r[d][i];bool ok=true;
                    for(int side:{0,1}){
                        U prev=0;int last=ord[0];
                        for(int j=1;j<=5;++j){
                            int v=g.r[d][(i+(side?-s:s)*j+k)%k];
                            if(g.N[v]&prev)ok=false;
                            ord[5*side+j]=v;prev|=bit(last);last=v;
                        }
                    }
                    if(!ok)continue;
                    int m=11;for(int v=0;v<n;++v)if(v!=d && find(ord,ord+11,v)==ord+11)
                        ord[m++]=v;
                    assert(m==n-1);Disk disk{};disk.n=m;
                    for(int u=0;u<m;++u)for(int v=0;v<m;++v)
                        if(g.N[ord[u]]&bit(ord[v]))disk.ns[u]|=bit(v);
                    disks.push_back(disk);
                }
            }
            if(n<16)for(int v=0;v<n;++v)for(int i=0;i<g.d[v];++i)
                for(int j=i+2;j<g.d[v];++j)if(j-i!=g.d[v]-1){
                    G b=g.split(v,i,j);if(keys.insert(b.canon()).second)next.push_back(b);
                }
        }lev.swap(next);
    }
    cout<<"spheres "<<count<<" deletion positions "<<nd<<" one-edge oriented sectors "
        <<total<<" all-vertices-good witnesses "<<wits<<" missing "<<missing
        <<" five-edge oriented sectors "<<disks.size()<<endl;
    assert(nd==613027 && total==12*nd-24*count && disks.size()==15058);
    return 2*disks.size();
}
const int P[2][4]={{0,2,1,3},{0,2,3,1}};
int img(int g,int q){int m=0;for(int c=0;c<4;++c)if(q&bit(c))m|=bit(P[g][c]);return m;}
struct Mode{
    int w[6];U clsL[4]{},clsR[2][4]{};
    vector<pair<int,int>> left,right[2];
    Mode(const char*s,int z){
        for(int j=0;j<6;++j)w[j]=s[j]-'0';
        assert(w[0]==0 && w[1]==1);int b=0;
        for(int j=1;j<=5;++j){
            clsL[w[j]]|=bit(j);for(int g:{0,1})clsR[g][P[g][w[j]]]|=bit(5+j);
            int base=bit(w[j-1]);if(j<5)base|=bit(w[j+1]);
            for(int q:{3,5,6,9,10,12})if((q&base)==base){
                if(z&bit(b))left.emplace_back(j,q);
                else for(int g:{0,1})right[g].emplace_back(5+j,img(g,q));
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
    U cls[4];for(int c=0;c<4;++c)cls[c]=A.clsL[c]|B_.clsR[g][c];cls[0]|=1;
    const M *bans[72];int k=0;
    auto demand=[&](int v,int q){
        U ns=d.ns[v];
        for(int c=0;c<4;++c)if(!(bit(c)&q) && (cls[c]&ns))return true;
        if(!(ns>>11))return false;
        bans[k++]=inside[ns>>11][q];return true;
    };
    for(auto [v,q]:A.left)if(!demand(v,q))return false;
    for(auto [v,q]:B_.right[g])if(!demand(v,q))return false;
    for(int v=11;v<d.n;++v)for(int q:{3,5,6,9,10,12})if(!demand(v,q))return false;
    assert(k<=72);int nx=1<<(2*(d.n-11));
    for(int i=0;64*i<nx;++i){
        M valid=nx<64?(M(1)<<nx)-1:~M(0);
        for(int z=0;valid && z<k;++z)valid&=~bans[z][i];
        if(!valid)continue;
        if(verify){
            int C[16]{},x=64*i+__builtin_ctzll(valid);
            for(int c=0;c<4;++c)for(U s=cls[c];s;s&=s-1)C[lo(s)]=c;
            for(int v=11;v<d.n;++v){C[v]=x&3;x>>=2;}
            U nb[16]{};
            for(int v=0;v<d.n;++v){
                for(U s=d.ns[v];s;s&=s-1)nb[v]|=bit(C[lo(s)]);
                if(v>=11)assert(pc(nb[v])>=3);
            }
            assert(C[0]==0 && (nb[0]&6)==6);
            for(int j=1;j<=5;++j)assert(C[j]==A.w[j] && C[5+j]==P[g][B_.w[j]]);
            for(auto [v,q]:A.left)assert(nb[v]&~U(q));
            for(auto [v,q]:B_.right[g])assert(nb[v]&~U(q));
        }return true;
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
def arr(x):
    return (ct.c_int*len(x))(*x)

def pool(level):
    out=[]
    for tail in itertools.product("0123",repeat=4):
        w="01"+''.join(tail)
        if level==0 and w[:5] not in ("01201","01301","01100"):continue
        if level>=1 and any(w[i]==w[i-2] for i in range(2,6)):continue
        nb=3+sum(3 if w[j-1]==w[j+1] else 1 for j in range(1,5))
        for z in range(1<<nb):
            if z.bit_count()>1+(level==2):continue
            out.append((w,z))
    return sorted(out,key=lambda a:(a!=("011001",1),a[1].bit_count(),a))

def try_pool(lib,N,level,hard,panel,deadline):
    modes=pool(level);m=len(modes);lib.resetm()
    for w,z in modes:lib.addm(w.encode(),z)
    print("five-edge full-column pool",level,"modes",m,flush=True)
    top=m;known=set();buf=(ct.c_int*8)()
    with Solver(name="g4") as s:
        s.add_clause(list(range(1,m+1)))
        def learn(id):
            nonlocal top
            table=(ct.c_ubyte*(m*m))();lib.matrix(id,table)
            raw=bytes(table);groups={}
            for b in range(m):
                col=raw[b*m:(b+1)*m]
                if col[b]:groups.setdefault(col,[]).append(b+1)
            disj=[]
            for col,eligible in groups.items():
                top+=1;disj.append(top);s.add_clause([-top]+eligible)
                for a,x in enumerate(col,1):
                    if not x:s.add_clause([-top,-a])
            s.add_clause(disj)
        for it in range(500):
            if time.monotonic()>deadline:return "budget"
            if not s.solve():
                print("full-column condition infeasible for this pool on",len(known),
                      "sector-steps",flush=True)
                return "expand"
            selected={v for v in s.get_model() if 1<=v<=m}
            if len(selected)>2:
                excl=set(range(1,m+1))-selected
                for a in sorted(selected):
                    if a in excl:continue
                    if s.solve(assumptions=[-x for x in excl|{a}]):
                        excl=set(range(1,m+1))-{v for v in s.get_model() if 1<=v<=m}
                selected=set(range(1,m+1))-excl
            core=[i-1 for i in sorted(selected)];cc=arr(core)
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
                    print("five-edge FULL-COLUMN CERTIFICATE",[modes[i] for i in core],
                          "sector-step count",N,"first full column counts by step",hist,
                          "learned sector-steps",len(known),flush=True)
                    return "solved"
            assert not known.intersection(bad)
            for id in dict.fromkeys((bad[0],bad[-1])):
                learn(id);known.add(id)
                if id not in hard:hard.append(id)
        return "budget"

with tempfile.TemporaryDirectory(prefix="seam-complete-") as tmp:
    path=Path(tmp);(path/"run.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-shared","-fPIC",
                    "run.cpp","-o","run.so"],cwd=path,check=True)
    lib=ct.CDLL(str(path/"run.so"))
    deadline=time.monotonic()+254
    N=lib.init();panel=random.Random(1411).sample(range(N),3000);hard=[]
    for level in range(3):
        status=try_pool(lib,N,level,hard,panel,deadline)
        if status!="expand":break
    print("five-edge simplification outcome",status,flush=True)
```
