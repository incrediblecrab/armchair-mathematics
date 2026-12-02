```python
# A single common transition suffices: (0,1,1) -> (0,2,2).
# Its relabelings give every transition between distinct nonzero seam
# colors. A cycle of any length >=3 can use all three such colors.
from pathlib import Path
import tempfile, subprocess, shutil, time, os

work = Path(tempfile.mkdtemp(prefix="sector-ring-"))
print("work", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using B=uint8_t;
constexpr int K=17;
inline int pc(unsigned x){return __builtin_popcount(x);}
inline int low(unsigned x){return __builtin_ctz(x);}
struct Sphere {
    int n=0;
    B d[K]{}, r[K][K]{};
    void add(int v,int a){r[v][d[v]++]=a;}
    int pos(int v,int a)const{for(int j=0;j<d[v];++j)if(r[v][j]==a)return j;abort();}
    void insert(int v,int j,int a){
        for(int k=d[v];k>j;--k)r[v][k]=r[v][k-1];
        r[v][j]=a;++d[v];
    }
    void check()const{
        int E2=0;
        for(int v=0;v<n;++v){
            assert(d[v]>=4); E2+=d[v]; unsigned used=1u<<v;
            for(int j=0;j<d[v];++j){
                int a=r[v][j],b=r[v][(j+1)%d[v]];
                assert(a<n && !(used&(1u<<a))); used|=1u<<a;
                assert(r[a][(pos(a,b)+1)%d[a]]==v);
            }
        }
        assert(E2==6*n-12);
    }
    Sphere split(int v,int i,int j)const{
        Sphere t=*this; int w=t.n++, a=r[v][i], b=r[v][j];
        t.d[v]=0;
        for(int k=0;k<=i;++k)t.add(v,r[v][k]);
        t.add(v,w);
        for(int k=j;k<d[v];++k)t.add(v,r[v][k]);
        for(int k=i;k<=j;++k)t.add(w,r[v][k]);
        t.add(w,v);
        t.insert(a,pos(a,v),w); t.insert(b,pos(b,v)+1,w);
        for(int k=i+1;k<j;++k){int u=r[v][k];t.r[u][pos(u,v)]=w;}
        return t;
    }
    string rooted(int v,int j,int s)const{
        B order[K]{}, parent[K]{}, ix[K]{}; fill(ix,ix+n,255);
        order[0]=v; parent[v]=r[v][j]; ix[v]=0; int size=1;
        string out;out.reserve(7*n);
        for(int k=0;k<size;++k){
            int u=order[k], i=pos(u,parent[u]);out+=char(d[u]);
            for(int z=0;z<d[u];++z){
                int a=r[u][i];
                if(ix[a]==255){ix[a]=size;order[size++]=a;parent[a]=u;}
                out+=char(ix[a]); i+=s;if(i<0)i+=d[u];if(i==d[u])i=0;
            }
        }
        assert(size==n);return out;
    }
    string canon()const{
        int md=*min_element(d,d+n);
        // Among minimum-degree roots select the least oriented neighbor
        // degree word first; this filter is itself an embedding invariant.
        uint64_t best=~uint64_t(0); string ans;
        assert(md<=5);
        for(int v=0;v<n;++v)if(d[v]==md)
            for(int j=0;j<md;++j)for(int s:{1,-1}){
                uint64_t w=0;int i=j;
                for(int k=0;k<md;++k){
                    w=w*32+d[r[v][i]];i+=s;if(i<0)i+=md;if(i==md)i=0;
                }
                if(w>best)continue;
                string t=rooted(v,j,s);
                if(w<best || ans.empty() || t<ans){best=w;ans=move(t);}
            }
        return ans;
    }
};
string file(int n){return to_string(n)+".rot";}
void generate(int top){
    Sphere o;o.n=6;
    for(int j=0;j<4;++j){
        o.add(0,2+j);o.add(1,2+(4-j)%4);
        int a=2+j;for(int u:{2+(j+1)%4,0,2+(j+3)%4,1})o.add(a,u);
    }
    vector<Sphere> lev={o};
    for(int n=6;n<=top;++n){
        ofstream f(file(n),ios::binary);assert(f);
        for(const auto &g:lev){
            g.check(); f.write((const char*)g.d,n);
            for(int v=0;v<n;++v)f.write((const char*)g.r[v],g.d[v]);
        }
        f.close();cout<<"generated "<<n<<" "<<lev.size()<<endl;
        if(n==top)break;
        vector<Sphere> next;unordered_set<string> seen;
        for(const auto &g:lev)for(int v=0;v<n;++v)
            for(int i=0;i<g.d[v];++i)for(int j=i+2;j<g.d[v];++j){
                if(j-i==g.d[v]-1)continue;
                Sphere t=g.split(v,i,j);
                if(seen.insert(t.canon()).second)next.push_back(t);
            }
        lev.swap(next);
    }
}
struct Search{
    unsigned cls[4]{},pairmask[K]{},end[K][K]{};
    int ne[K]{},ord[K]{},k=0; unsigned long long nodes=0;
    unsigned seen(unsigned set)const{
        unsigned ans=0;for(int c=0;c<4;++c)if(set&cls[c])ans|=1u<<c;
        return ans;
    }
    bool rec(int i){
        ++nodes;if(i==k)return true;
        int v=ord[i]; unsigned allow=15u&~seen(pairmask[v]), bit=1u<<v;
        for(int j=0;allow && j<ne[v];++j){
            unsigned m=seen(end[v][j]);
            if(pc(m)<2)return false;
            if(pc(m)==2)allow&=~m;
        }
        for(int j=0;j<4;++j){
            int c=(v+j+i)&3;if(!(allow&(1u<<c)))continue;
            cls[c]|=bit;if(rec(i+1))return true;cls[c]^=bit;
        }
        return false;
    }
    bool solve(int n,const unsigned *N,int del,int h,int a,int b,int x,int y){
        cls[0]=1u<<h;cls[1]=(1u<<a)|(1u<<b);cls[2]=(1u<<x)|(1u<<y);
        unsigned free=((1u<<n)-1)&~(cls[0]|cls[1]|cls[2]|(1u<<del));
        unsigned req=((1u<<n)-1)&~((1u<<del)|(1u<<h)|(1u<<x)|(1u<<y));
        unsigned large[K];int nl=0;
        for(unsigned vs=req;vs;vs&=vs-1){
            unsigned S=N[low(vs)]&~(1u<<del);
            assert(pc(S)>=3);
            int pinned=pc(seen(S));
            if(pinned+pc(free&S)<3)return false;
            if(pinned==3)continue;
            if(pc(S)==3){
                for(int c=0;c<4;++c)if(pc(cls[c]&S)>1)return false;
                for(unsigned t=S;t;t&=t-1)pairmask[low(t)]|=S&~(1u<<low(t));
            }else large[nl++]=S;
        }
        unsigned assigned=~free;
        for(unsigned rem=free;rem;){
            int best=-1,bscore=-1;
            for(unsigned t=rem;t;t&=t-1){
                int v=low(t);int score=3*pc(pairmask[v]&assigned)+pc(pairmask[v]);
                if(score>bscore){bscore=score;best=v;}
            }
            ord[k++]=best;rem^=1u<<best;assigned|=1u<<best;
        }
        for(int j=0;j<nl;++j){
            int i=k-1;while(i>=0 && !(large[j]&(1u<<ord[i])))--i;
            assert(i>=0);int v=ord[i];end[v][ne[v]++]=large[j];
        }
        return rec(0);
    }
};
void test(int n,int start,int count){
    ifstream f(file(n),ios::binary);assert(f);
    f.seekg((long long)start*(7*n-12));
    ofstream failures(to_string(n)+"-"+to_string(start)+".bad");
    long long disks=0,sectors=0,ok=0,hub3=0,both=0,nodes=0;int done=0;
    for(;done<count;++done){
        Sphere g;g.n=n;if(!f.read((char*)g.d,n))break;
        unsigned N[K]{};
        for(int v=0;v<n;++v){
            f.read((char*)g.r[v],g.d[v]);assert(f);
            for(int j=0;j<g.d[v];++j)N[v]|=1u<<g.r[v][j];
        }
        for(int d=0;d<n;++d){
            int len=g.d[d];if(len<5)continue;bool used=false;
            for(int i=0;i<len;++i)for(int s:{1,-1}){
                auto rim=[&](int j){return int(g.r[d][(i+j*s+len)%len]);};
                int h=rim(0),a=rim(1),b=rim(2),x=rim(-1),y=rim(-2);
                if(N[h]&((1u<<b)|(1u<<y)))continue;
                used=true;++sectors;Search t;
                if(!t.solve(n,N,d,h,a,b,x,y)){
                    failures<<start+done<<" "<<d<<" "<<i<<" "<<s<<"\n";
                    if(sectors-ok<=3 && start==0)
                        cout<<"absent pinned transition n,sphere,d,h,a,b,x,y: "
                            <<n<<" "<<start+done<<" "<<d<<" "<<h<<" "
                            <<a<<" "<<b<<" "<<x<<" "<<y<<endl;
                }else{
                    // Independently decode the witness and accumulate *open*
                    // neighborhood masks directly from the rotation system.
                    int C[K];for(int v=0;v<n;++v){
                        unsigned z=t.seen(1u<<v);assert(pc(z)==int(v!=d));
                        C[v]=z?low(z):-1;
                    }
                    assert(C[h]==0 && C[a]==1 && C[b]==1 && C[x]==2 && C[y]==2);
                    unsigned M[K]{};
                    for(int v=0;v<n;++v)if(v!=d){
                        for(int j=0;j<g.d[v];++j){
                            int u=g.r[v][j];if(u!=d)M[v]|=1u<<C[u];
                        }
                        if(v!=h && v!=x && v!=y)assert(pc(M[v])>=3);
                    }
                    assert((M[h]&6)==6);
                    hub3+=pc(M[h])>=3;both+=pc(M[x])>=3 && pc(M[y])>=3;++ok;
                }
                nodes+=t.nodes;
            }
            disks+=used;
        }
    }
    cout<<"result "<<n<<" "<<start<<" "<<done<<" "<<disks<<" "<<sectors<<" "
        <<ok<<" "<<hub3<<" "<<both<<" "<<nodes<<endl;
}
int main(int argc,char**argv){
    if(string(argv[1])=="gen")generate(atoi(argv[2]));
    else test(atoi(argv[2]),atoi(argv[3]),atoi(argv[4]));
}
'''
(work/"sector.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","sector.cpp","-o","sector"],cwd=work,check=True)
begin=time.monotonic()
subprocess.run(["./sector","gen","16"],cwd=work,check=True,timeout=140)
print("columns: sphere_order first_index spheres disks_with_ports oriented_sectors "
      "pinned_witnesses hub_already_good both_ports_already_good DFS_nodes",flush=True)
for n in range(7,17):
    count=(work/f"{n}.rot").stat().st_size//(7*n-12)
    total=npending=0
    sums=[0]*7
    for start in range(0,count,1000):
        if time.monotonic()-begin>240:
            npending=count-start
            break
        p=subprocess.run(["./sector","test",str(n),str(start),"1000"],cwd=work,
                         text=True,capture_output=True,check=True)
        for line in p.stdout.splitlines():
            if line.startswith("result "):
                nums=list(map(int,line.split()[3:]))
                sums=[a+b for a,b in zip(sums,nums)]
            else: print(line,flush=True)
    print("order",n,"totals",sums,"untested",npending,flush=True)
    if npending:break
```
