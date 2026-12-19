```python
from itertools import combinations, permutations
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Independent all-length check by path packing rather than vertex-deletion
# reachability. Also try omitting the previous shifted-heavy fan filter.
I = range(4)
pairs = [(i,j) for i in I for j in I]
ps = list(permutations(I))
def mask(es): return sum(1 << (4*i+j) for i,j in es)
def edges(m): return [e for e in pairs if m & (1 << (4*e[0]+e[1]))]
def margins(m):
    es = edges(m)
    return (tuple(sum(u==i for u,v in es) for i in I),
            tuple(sum(v==j for u,v in es) for j in I))
def tr(m,a,b,rev):
    return mask((b[j],a[i]) if rev else (a[i],b[j]) for i,j in edges(m))
trees,seen = [],set()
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
            for rev in (0,1):
                g=tr(h,a,b,rev)
                seen.add(g)
                if g==h: aut.append((a,b,rev))
    trees.append((h,aut))
bases=[]
for q in (1,2,3):
    light=defaultdict(list)
    for es in combinations(pairs,q):
        m=mask(es); light[margins(m)].append(m)
    off=[(i,j) for i,j in pairs if i!=j]
    misses=[(mask(es),*margins(mask(es))) for es in combinations(off,q)]
    for h,aut in trees:
        do,di=margins(h); seen=set()
        for r,ro,ri in misses:
            if any(x>=y for x,y in zip(ro,do)): continue
            for c,co,ci in misses:
                if any(x>=y for x,y in zip(ci,di)): continue
                for Q in light[co,ri]:
                    if (r,c,Q) in seen: continue
                    for a,b,rev in aut:
                        rr,cc=tr(r,a,a,rev),tr(c,b,b,rev)
                        seen.add((cc if rev else rr,rr if rev else cc,tr(Q,b,a,rev)))
                    A=([(i,j) for i,j in off if (i,j) not in edges(r)]
                       +[(4+i,4+j) for i,j in off if (i,j) not in edges(c)]
                       +[(i,4+j) for i,j in edges(h)]+[(4+i,j) for i,j in edges(Q)])
                    bases.append(sum(1<<(8*i+j) for i,j in A))
assert len(bases)==4440

src=r'''
#include <algorithm>
#include <array>
#include <vector>
#include <fstream>
#include <iostream>
#include <cstdint>
#include <cassert>
using namespace std;
using U=uint64_t; using M=unsigned;
int pc(U x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctzll(x);}
int ch[32][6],ofs[6],pos[64];
int rankm(M x){int k=0,r=0;for(;x;x&=x-1)r+=ch[lo(x)][++k];return ofs[k]+r;}
struct Sub{M m;int ix[4];};
struct Tab{vector<Sub> sets[5];int off[6];};
Tab prep(int n){
    Tab t;for(int k=0;k<=5;k++)t.off[k]=ofs[k]=k?ofs[k-1]+ch[n][k-1]:0;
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
        int i=ofs[k];for(auto&s:t.sets[k]){
            int z=ok[i];for(int j=0;j<k;j++)z|=ok[s.ix[j]];ok[i++]=z;
        }
    }return ok;
}
struct Pack{
    U a=0,b=0;
    void put(int p){if(p<64)a|=U(1)<<p;else b|=U(1)<<(p-64);}
    bool get(int p) const{return p<64?(a>>p&1):(b>>(p-64)&1);}
    Pack operator&(Pack s)const{return {a&s.a,b&s.b};}
    explicit operator bool()const{return a||b;}
};
Pack all,diag,cinok[4][16],coutok[4][16],hall[9][16][16];
int ix[16][16],cap[9][9][256]; // 8 is the absent-terminal sentinel
using Mat=array<unsigned short,16>;
Mat matrix(Pack a){
    Mat m{};for(int i=0;i<16;i++)for(int j=0;j<16;j++)
        if(pc(i)==pc(j)&&a.get(ix[i][j]))m[i]|=1<<j;
    return m;
}
Pack transpose(const Mat&m){
    Pack a;for(int i=0;i<16;i++)for(int t=m[i];t;t&=t-1)a.put(ix[lo(t)][i]);
    return a;
}
Mat times(const Mat&a,const Mat&b){
    Mat c{};for(int i=0;i<16;i++)for(int j=a[i];j;j&=j-1)c[i]|=b[lo(j)];
    return c;
}
struct Env{
    int o[8],in[8],heads[16]{},tails[16]{},tl[256]{},hd[256]{},shiftH=0;
    Env(const Base&b,M p){
        copy(b.out,b.out+8,o);copy(b.in,b.in+8,in);int j=0;
        for(M a=p;a;a&=a-1,j++){
            int e=lo(a),u=b.u[e],v=b.v[e];
            o[u]^=1<<v;in[v]^=1<<u;tl[1<<u]|=1<<j;hd[1<<v]|=1<<j;
            heads[1<<j]=1<<v;tails[1<<j]=1<<u;
            if(e<7)shiftH|=1<<j;
        }
        for(int a=1;a<16;a++)if(a&(a-1)){
            heads[a]=heads[a&(a-1)]|heads[a&-a];tails[a]=tails[a&(a-1)]|tails[a&-a];
        }
    }
    int screen(){
        if(pc(heads[15])<3||pc(tails[15])<3)return 0;
        unsigned char oo[256],ii[256];int prot=0;
        for(int z=1;z<256;z++){
            int a=z&-z,d=z^a;
            if(d){
                tl[z]=tl[d]|tl[a];hd[z]=hd[d]|hd[a];
                oo[z]=oo[d]|oo[a];ii[z]=ii[d]|ii[a];
            }else{oo[z]=o[lo(z)];ii[z]=in[lo(z)];}
            int no=pc(oo[z]&~z),ni=pc(ii[z]&~z);
            if(no+pc(heads[tl[z]])<3||ni+pc(tails[hd[z]])<3)return 0;
            if(no+pc(tl[z])==3)prot|=tl[z];
            if(ni+pc(hd[z])==3)prot|=hd[z];
        }return (shiftH&~prot)?1:2;
    }
    // Complete a pair of boundary selections by a bipartite matching.
    // A dummy loop means an ordinary vertex is unused. At the source
    // use three row copies, no column; at the sink do the reverse.
    // Only the source-to-sink edge could be reused by copies, and in
    // these tests that edge is deleted. Thus ordinary Hall is exact.
    Pack transfer(int x,int y){
        Pack a=all;unsigned char neigh[256]{};int row[8];
        for(int i=0;i<8;i++){
            int oc=(i==x?3:i==y?0:1),ic=(i==y?3:i==x?0:1);
            a=a&coutok[oc][tl[1<<i]]&cinok[ic][hd[1<<i]];
            row[i]=i==x?(o[i]&~(1<<y)):i==y?0:o[i]|(1<<i);
        }
        for(int z=1;z<256 && a;z++){
            int n=neigh[z]=neigh[z&(z-1)]|row[lo(z)];
            int h=cap[y][x][n]-cap[x][y][z];
            if(h<4)a=a&hall[max(-5,h)+5][tl[z]][hd[n]];
        }return a;
    }
};
int main(int argc,char**argv){
    for(int i=0;i<32;i++){ch[i][0]=1;for(int j=1;j<=5&&j<=i;j++)ch[i][j]=ch[i-1][j-1]+ch[i-1][j];}
    Tab tabs[3];for(int n=28;n<=30;n++)tabs[n-28]=prep(n);
    for(int s=0;s<256;s++)if(pc(s)==2)for(int u=1;u<256;u++)if(!(u&s)){
        int v=255^(s|u);if(!v)continue;U c=0;
        for(int z=u;z;z&=z-1)c|=U(v)<<(8*lo(z));cuts.push_back(c);
    }
    int k=0;for(int i=0;i<16;i++)for(int j=0;j<16;j++)if(pc(i)==pc(j)){
        ix[i][j]=k;all.put(k);if(i==j)diag.put(k);
        for(int t=0;t<16;t++){
            for(int c=0;c<=3;c++){
                if(pc(t&i)<=c)cinok[c][t].put(k);
                if(pc(t&j)<=c)coutok[c][t].put(k);
            }
            for(int g=0;g<16;g++)for(int h=-5;h<=3;h++)
                if(pc(i&g)-pc(j&t)<=h)hall[h+5][t][g].put(k);
        }k++;
    }assert(k==70);
    for(int x=0;x<=8;x++)for(int y=0;y<=8;y++)for(int z=0;z<256;z++)
        cap[x][y][z]=pc(z)+2*((z>>x)&1)-((z>>y)&1);
    U a,total=0,nlocal=0,count[3][5]{};int maxpowers=0,nb=0;
    ifstream f(argv[1]);
    while(f>>a){
        ++nb;Base b(a);auto&t=tabs[b.n-28];auto ok=local(b,t);int ix=t.off[4];
        total+=t.sets[4].size();
        for(auto&s:t.sets[4]){
            if(ok[ix++]!=127)continue;nlocal++;
            Env d(b,s.m);int c=d.screen();if(!c)continue;count[c][0]++;
            Pack ordinary=d.transfer(8,8),repeat=ordinary&diag;Pack special[7];int n=0;
            bool cert=false;
            for(int e=0;e<7&&!cert;e++)if(!(s.m>>e&1)){
                special[n]=d.transfer(b.u[e],b.v[e]);
                cert=bool(special[n++]&repeat);
            }
            if(cert){count[c][1]++;continue;}
            Mat m=matrix(ordinary),p=m;vector<Mat> powers;int uniform=(1<<n)-1;
            bool everyPower=true;
            while(find(powers.begin(),powers.end(),p)==powers.end()){
                powers.push_back(p);Pack ret=transpose(p);int bypass=0;
                for(int j=0;j<n;j++)if(special[j]&ret)bypass|=1<<j;
                uniform&=bypass;everyPower&=bool(bypass);p=times(p,m);
            }
            maxpowers=max(maxpowers,int(powers.size()));
            if(uniform)count[c][2]++;
            else if(everyPower)count[c][3]++;
            else count[c][4]++;
        }
    }
    cout<<"bases "<<nb<<" foursets "<<total<<" local "<<nlocal<<endl;
    cout<<"columns: tested; repeatable diagonal bypass; same arc bypassed at every power;"
        <<" bypass arc varies with power; unshifted tests inconclusive"<<endl;
    for(int c:{1,2}){
        cout<<(c==1?"fail shifted-heavy fan test:":"pass shifted-heavy fan test:");
        for(U v:count[c])cout<<' '<<v;cout<<endl;
    }
    cout<<"maximum number of distinct positive ordinary powers when needed: "<<maxpowers<<endl;
}
'''
with TemporaryDirectory(prefix="pack-fourlane-") as tmp:
    w=Path(tmp)
    (w/"bases").write_text("\n".join(map(str,bases))+"\n")
    (w/"test.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-march=native",
                    "-std=c++17",str(w/"test.cpp"),"-o",str(w/"test")],check=True)
    subprocess.run([str(w/"test"),str(w/"bases")],check=True)
```
