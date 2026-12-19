```python
from pathlib import Path
from itertools import combinations, permutations
from collections import defaultdict, Counter
import tempfile, shutil, subprocess

# Classify each heavy arc by an exact separator test over ALL lengths >= 2.
# This uses the dual (vertex-deletion) formulation: ordinary layers propagate
# reachability on four lanes rather than packing paths on the 16 lane subsets.
w = next((p for p in Path(".").glob("fourlane-*") if (p/"bases").is_file()), None)
if w is None:
    w = Path(tempfile.mkdtemp(prefix="fourlane-", dir="."))
    I = range(4)
    pairs = [(i,j) for i in I for j in I]
    ps = list(permutations(I))
    def mask(es): return sum(1 << (4*i+j) for i,j in es)
    def edges(m): return [(i,j) for i,j in pairs if m >> (4*i+j) & 1]
    def margins(m):
        es = edges(m)
        return tuple(sum(u==i for u,v in es) for i in I), tuple(sum(v==j for u,v in es) for j in I)
    def tr(m,a,b,r):
        return mask((b[j],a[i]) if r else (a[i],b[j]) for i,j in edges(m))
    trees,seen=[],set()
    for es in combinations(pairs,7):
        h=mask(es)
        if h in seen: continue
        U={0}
        for _ in range(7):
            for i,j in es:
                if i in U or 4+j in U: U.update([i,4+j])
        if len(U)<8: continue
        aut=[]
        for a in ps:
            for b in ps:
                for r in (0,1):
                    hh=tr(h,a,b,r)
                    seen.add(hh)
                    if hh==h: aut.append((a,b,r))
        trees.append((h,aut))
    bases=[]
    for q in (1,2,3):
        light=defaultdict(list)
        for es in combinations(pairs,q):
            m=mask(es); light[margins(m)].append(m)
        misses=[(mask(es),*margins(mask(es))) for es in combinations([e for e in pairs if e[0]!=e[1]],q)]
        for H,aut in trees:
            do,di=margins(H); seen=set()
            for r,ro,ri in misses:
                if any(x>=y for x,y in zip(ro,do)): continue
                for c,co,ci in misses:
                    if any(x>=y for x,y in zip(ci,di)): continue
                    for Q in light[co,ri]:
                        if (r,c,Q) in seen: continue
                        for a,b,rev in aut:
                            rr,cc=tr(r,a,a,rev),tr(c,b,b,rev)
                            seen.add((cc if rev else rr,rr if rev else cc,tr(Q,b,a,rev)))
                        arcs=([(i,j) for i,j in pairs if i!=j and (i,j) not in edges(r)]
                            +[(4+i,4+j) for i,j in pairs if i!=j and (i,j) not in edges(c)]
                            +[(i,4+j) for i,j in edges(H)]+[(4+i,j) for i,j in edges(Q)])
                        bases.append(sum(1<<(8*i+j) for i,j in arcs))
    assert len(bases)==4440
    (w/"bases").write_text("\n".join(map(str,bases))+"\n")

src=r'''
#include <algorithm>
#include <array>
#include <vector>
#include <fstream>
#include <iostream>
#include <cstdint>
#include <cassert>
using namespace std;
using U=uint64_t;
using M=unsigned;
int pc(U x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctzll(x);}
int binom[32][6],ofs[6],pos[64];
int rankm(M x){int k=0,r=0;for(;x;x&=x-1)r+=binom[lo(x)][++k];return ofs[k]+r;}
struct Sub{M m;int ix[4];};
struct Tab{vector<Sub> sets[5];int off[6];};
Tab prep(int n){
    Tab t;for(int k=0;k<=5;k++)t.off[k]=ofs[k]=k?ofs[k-1]+binom[n][k-1]:0;
    for(int k=1;k<=4;k++)for(M m=(1u<<k)-1;m<(1u<<n);){
        Sub s{};s.m=m;int j=0;
        for(M a=m;a;a&=a-1)s.ix[j++]=rankm(m^(a&-a));
        t.sets[k].push_back(s);M v=m&-m,r=m+v;m=r|(((m^r)>>2)/v);
    }return t;
}
struct Base{
    U A,H=0;int n=0,u[32],v[32],out[8]{},in[8]{};
    Base(U a):A(a){
        for(int i=0;i<4;i++)H|=A&(U(240)<<(8*i));
        for(U d:{H,A^H})for(;d;d&=d-1){
            int p=lo(d),x=p/8,y=p%8;pos[p]=n;u[n]=x;v[n++]=y;out[x]|=1<<y;in[y]|=1<<x;
        }
    }
};
vector<U>cuts;
vector<unsigned char> local(const Base&b,const Tab&t){
    copy(t.off,t.off+6,ofs);vector<unsigned char> ok(ofs[5]);
    for(int e=0;e<7;e++)ok[rankm(1u<<e)]|=1<<e;
    for(U c:cuts){
        U d=c&b.A,h=d&b.H;if(!h||pc(d)>5)continue;
        M a=0;for(U f=d;f;f&=f-1)a|=1u<<pos[lo(f)];
        for(;h;h&=h-1){int e=pos[lo(h)];ok[rankm(a^(1u<<e))]|=1<<e;}
    }
    for(int k=1;k<=4;k++){
        int i=ofs[k];
        for(auto&s:t.sets[k]){int z=ok[i];for(int j=0;j<k;j++)z|=ok[s.ix[j]];ok[i++]=z;}
    }return ok;
}
int flood(int z,int ban,const int*o){
    int seen=z&~ban,front=seen;
    while(front){
        int add=0;for(int a=front;a;a&=a-1)add|=o[lo(a)];
        front=add&~(seen|ban);seen|=front;
    }return seen;
}
int act(int m,int a){
    int z=0;for(;a;a&=a-1)z|=(m>>(4*lo(a)))&15;return z;
}
int mul(int a,int b){
    int c=0;for(int i=0;i<4;i++)c|=act(b,(a>>(4*i))&15)<<(4*i);return c;
}
using Fam=vector<int>;
void addmin(Fam& f,int m){
    for(int a:f)if((a&m)==a)return;
    f.erase(remove_if(f.begin(),f.end(),[m](int a){return (a&m)==m;}),f.end());
    f.push_back(m);
}
Fam prod(const Fam&a,const Fam&b){
    Fam c;for(int x:a)for(int y:b)addmin(c,mul(x,y));return c;
}
const int ID=0x8421;
struct Env{
    int o[8],in[8],u[4],v[4],heads[16]{},tails[16]{},tl[256]{},hd[256]{};
    int shiftedH=0,built=-1;Fam F[3],star,one;
    Env(const Base&b,M p){
        copy(b.out,b.out+8,o);copy(b.in,b.in+8,in);int j=0;
        for(M a=p;a;a&=a-1,j++){
            int e=lo(a),x=u[j]=b.u[e],y=v[j]=b.v[e];
            o[x]^=1<<y;in[y]^=1<<x;tl[1<<x]|=1<<j;hd[1<<y]|=1<<j;
            heads[1<<j]=1<<y;tails[1<<j]=1<<x;
            if(e<7)shiftedH|=1<<j;
        }
        for(int a=1;a<16;a++)if(a&(a-1)){
            heads[a]=heads[a&(a-1)]|heads[a&-a];tails[a]=tails[a&(a-1)]|tails[a&-a];
        }
    }
    bool fan(){
        unsigned char oo[256],ii[256];int prot=0;
        for(int z=1;z<256;z++){
            int a=z&-z,d=z^a;
            if(d){
                tl[z]=tl[d]|tl[a];hd[z]=hd[d]|hd[a];
                oo[z]=oo[d]|oo[a];ii[z]=ii[d]|ii[a];
            }else{oo[z]=o[lo(z)];ii[z]=in[lo(z)];}
            int no=pc(oo[z]&~z),ni=pc(ii[z]&~z);
            if(no+pc(heads[tl[z]])<3||ni+pc(tails[hd[z]])<3)return false;
            if(no+pc(tl[z])==3)prot|=tl[z];
            if(ni+pc(hd[z])==3)prot|=hd[z];
        }return !(shiftedH&~prot);
    }
    int relation(int ban){
        int m=0;for(int i=0;i<4;i++)m|=tl[flood(1<<v[i],ban,o)]<<(4*i);return m;
    }
    void build(int k){
        while(built<k){
            built++;
            if(!built){
                int a=relation(0),b=a;Fam seen;
                while(find(seen.begin(),seen.end(),b)==seen.end()){
                    seen.push_back(b);addmin(F[0],b);b=mul(b,a);
                }
                star=F[0];addmin(star,ID);
            }else if(built==1){
                for(int i=0;i<8;i++)addmin(one,relation(1<<i));
                F[1]=prod(prod(star,one),star);
                for(int m:F[0])addmin(F[1],m);
            }else{
                Fam two;
                for(int i=0;i<8;i++)for(int j=0;j<i;j++)addmin(two,relation((1<<i)|(1<<j)));
                F[2]=prod(prod(star,two),star);
                for(int m:prod(prod(F[1],one),star))addmin(F[2],m);
                for(int m:F[1])addmin(F[2],m);
            }
        }
    }
    // A nonshifted arc occupies one distinguished layer; a shifted arc
    // occupies two. All other layers are a single four-by-four relation.
    bool can_be_critical(int x,int y,bool shifted){
        int g[16]{},n=shifted?16:8,shift=shifted?8:0,t=y+shift;
        for(int i=0;i<8;i++){g[i]=o[i];if(shifted)g[8+i]=o[i]<<8;}
        if(shifted){
            for(int j=0;j<4;j++)if(u[j]!=x||v[j]!=y)g[u[j]]|=1<<(8+v[j]);
        }else g[x]&=~(1<<y);
        auto fails=[&](int ban,int k){
            int r=flood(1<<x,ban,g);
            if(r&(1<<t))return false;
            build(k);
            auto separated=[&](int m){
                int z=r;
                for(;;){
                    int a=heads[act(m,tl[(z>>shift)&255])]&~(z|ban);
                    if(!a)return true;
                    z|=flood(a,ban,g);
                    if(z&(1<<t))return false;
                }
            };
            // Zero ordinary layers is possible precisely for shifted arcs
            // (length two); with zero layers the return lanes are direct.
            if(shifted&&separated(ID))return true;
            for(int m:F[k])if(separated(m))return true;
            return false;
        };
        int allowed=((1<<n)-1) ^ ((1<<x)|(1<<t));
        for(int a=allowed;a;a&=a-1)for(int b=a&(a-1);b;b&=b-1)
            if(fails((a&-a)|(b&-b),0))return true;
        for(int a=allowed;a;a&=a-1)if(fails(a&-a,1))return true;
        return fails(0,2);
    }
};
int main(int argc,char**argv){
    for(int i=0;i<32;i++){binom[i][0]=1;for(int j=1;j<=5&&j<=i;j++)binom[i][j]=binom[i-1][j-1]+binom[i-1][j];}
    Tab tabs[3];for(int n=28;n<=30;n++)tabs[n-28]=prep(n);
    for(int s=0;s<256;s++)if(pc(s)==2)for(int u=1;u<256;u++)if(!(u&s)){
        int v=255^(s|u);if(!v)continue;
        U c=0;for(int z=u;z;z&=z-1)c|=U(v)<<(8*lo(z));cuts.push_back(c);
    }
    ifstream f(argv[1]);ofstream out(argv[2]);U a,total=0,nlocal=0,nfan=0,nint=0,nall=0;
    int nb=0;U hist[5]{};
    while(f>>a){
        ++nb;Base b(a);auto&t=tabs[b.n-28];auto ok=local(b,t);int ix=t.off[4];
        total+=t.sets[4].size();
        for(auto&s:t.sets[4]){
            if(ok[ix++]!=127)continue;
            nlocal++;Env d(b,s.m);if(!d.fan())continue;nfan++;
            bool good=true;
            for(int e=0;e<7&&good;e++)if(!(s.m>>e&1))
                good=d.can_be_critical(b.u[e],b.v[e],false);
            if(!good)continue;nint++;
            for(int e=0;e<7&&good;e++)if(s.m>>e&1)
                good=d.can_be_critical(b.u[e],b.v[e],true);
            if(!good)continue;nall++;hist[pc(s.m&127)]++;
            U p=0;for(M z=s.m;z;z&=z-1)p|=U(1)<<(8*b.u[lo(z)]+b.v[lo(z)]);
            out<<a<<' '<<p<<'\n';
        }
    }
    cout<<"bases "<<nb<<" foursets "<<total<<" local "<<nlocal<<" fan "<<nfan
        <<" all unshifted individually separable at some length "<<nint
        <<" all seven individually separable at some length "<<nall<<endl;
    cout<<"survivors by number of shifted heavy lanes:";for(U x:hist)cout<<' '<<x;cout<<endl;
}
'''
(w/"alllength.cpp").write_text(src)
exe=w/"alllength"
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(w/"alllength.cpp"),"-o",str(exe)],check=True)
subprocess.run([str(exe.resolve()),str(w/"bases"),str(w/"survivors")],check=True)
surv=Counter()
with (w/"survivors").open() as f:
    for line in f:
        a,p=map(int,line.split())
        surv[a]+=1
print("distinct surviving base representatives:",len(surv),"first surviving (base, P) words:",
      (w/"survivors").read_text().splitlines()[:3])
print("work:",w)
```
