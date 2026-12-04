```python
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Bound the exchange distance for every mixed anchor on a support at once.
# Unlike intersecting all spectra of the same density, keep the exact local
# length spectrum of each five-bucket support. Count Cartesian products of
# spectra by interval bounds; when those bounds disagree, subdivide.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using Wide=unsigned __int128;
struct DP { U p[5][64]{}; };
struct Entry { U f,n; unsigned rep; };
struct Node { U lo,hi,n; int a=-1,b=-1; unsigned rep; };
struct Tree { vector<Node> nodes; int root; };
using Table=array<Tree,21>;
unordered_map<U,Entry> tab[2][21];
int pred[4][4][64],K;
void emit(int h,unsigned word,U f){
    for(int low=0;low<2;low++){
        if(low && (word&1))continue;
        auto& m=tab[low][h];auto it=m.find(f);
        if(it==m.end())m.emplace(f,Entry{f,1,word});else it->second.n++;
    }
}
void enumerate(int i,int h,unsigned word,const DP& d){
    if(i==20){emit(h,word,d.p[K][0]);return;}
    DP no,yes;
    int t=i%4;
    for(int k=0;k<=K;k++)for(int s=0;s<(t==3?16:64);s++){
        int r=t==3?4*s:s;
        U z=d.p[k][r];
        no.p[k][s]=z;
        z|=d.p[k][pred[t][1][r]]<<1;
        z|=d.p[k][pred[t][2][r]]<<2;
        if(K==0 || k>0)
            z|=d.p[K==0?0:k-1][pred[t][3][r]]<<3;
        yes.p[k][s]=z;
    }
    enumerate(i+1,h,word,no);
    enumerate(i+1,h+1,word|(1u<<i),yes);
}
int build(vector<Entry>& es,int l,int r,vector<Node>& ns){
    int id=ns.size();
    Node p{~U(0),0,0,-1,-1,es[l].rep};
    for(int i=l;i<r;i++){p.lo&=es[i].f;p.hi|=es[i].f;p.n+=es[i].n;}
    ns.push_back(p);
    if(l+1==r)return id;
    U varying=p.lo^p.hi;
    int pick=-1,best=r-l+1;
    while(varying){
        int b=__builtin_ctzll(varying);varying&=varying-1;
        int n=0;for(int i=l;i<r;i++)n+=(es[i].f>>b)&1;
        int cost=abs(2*n-(r-l));
        if(cost<best){best=cost;pick=b;}
    }
    assert(pick>=0);
    int m=partition(es.begin()+l,es.begin()+r,[&](Entry e){return !(e.f>>pick&1);})-es.begin();
    int a=build(es,l,m,ns),b=build(es,m,r,ns);
    ns[id].a=a;ns[id].b=b;
    return id;
}
bool hits(U a,U b,U c){
    // Bit i of rev denotes length 68-i in block C.
    U r=c;
    r=((r>>1)&0x5555555555555555ULL)|((r&0x5555555555555555ULL)<<1);
    r=((r>>2)&0x3333333333333333ULL)|((r&0x3333333333333333ULL)<<2);
    r=((r>>4)&0x0f0f0f0f0f0f0f0fULL)|((r&0x0f0f0f0f0f0f0f0fULL)<<4);
    r=__builtin_bswap64(r);
    Wide rev=Wide(r)<<5;
    while(a){int j=__builtin_ctzll(a);a&=a-1;if((Wide(b)<<j)&rev)return true;}
    return false;
}
U passed=0,failed=0,calls=0;
array<unsigned,3> example{};
void join(array<const Tree*,3> ts,array<int,3> id){
    calls++;
    const auto &a=ts[0]->nodes[id[0]],&b=ts[1]->nodes[id[1]],&c=ts[2]->nodes[id[2]];
    U w=a.n*b.n*c.n;
    if(hits(a.lo,b.lo,c.lo)){passed+=w;return;}
    if(!hits(a.hi,b.hi,c.hi)){
        if(!failed)example={a.rep,b.rep,c.rep};
        failed+=w;return;
    }
    int k=-1,best=0;
    for(int j=0;j<3;j++){
        auto &p=ts[j]->nodes[id[j]];
        int s=__builtin_popcountll(p.hi^p.lo);
        if(s>best){best=s;k=j;}
    }
    assert(k>=0);
    auto &p=ts[k]->nodes[id[k]];
    id[k]=p.a;join(ts,id);
    id[k]=p.b;join(ts,id);
}
int main(int argc,char**argv){
    K=atoi(argv[1]);
    for(int t=0;t<4;t++)for(int m=0;m<4;m++)for(int s=0;s<64;s++){
        int p=0;for(int i=0;i<3;i++)
            p|=((((s>>(2*i))&3)-m*(((4+t)>>i)&1)+4)&3)<<(2*i);
        pred[t][m][s]=p;
    }
    DP d;for(int k=0;k<=K;k++)d.p[k][0]=1;
    enumerate(0,0,0,d);
    Table trees[2];
    int sig=0;
    for(int low=0;low<2;low++)for(int h=0;h<=20;h++){
        vector<Entry> es;
        for(auto kv:tab[low][h])es.push_back(kv.second);
        sig+=es.size();auto& t=trees[low][h];
        if(es.size())t.root=build(es,0,es.size(),t.nodes);
    }
    for(int i=0;i<=19;i++)for(int j=0;j<=20;j++){
        int k=38-i-j;if(k<0||k>20)continue;
        auto &a=trees[1][i],&b=trees[0][j],&c=trees[0][k];
        join({&a,&b,&c},{a.root,b.root,c.root});
    }
    cout<<"RESULT "<<passed<<" "<<failed<<" "<<calls<<" "<<sig<<"\n";
    if(failed)cout<<"BLOCK_MISS "<<example[0]<<" "<<example[1]<<" "<<example[2]<<"\n";
}
'''
def verify(H):
    tagpred=[[sum(((((s>>(2*i))&3)-((t>>(2-i))&1))%4)<<(2*i)
                  for i in range(3)) for s in range(64)] for t in range(8)]
    d=[1]+[0]*63
    for j in reversed(range(17)):
        for v in H*3+list(range(5)):
            if max(0,v.bit_length()-1)!=j: continue
            t=(v<<2)>>j
            d=[u+(d[p]<<120) for u,p in zip(d,tagpred[t])]
        d=d[::4]+[0]*48
    return tuple((d[0]>>(120*n))&((1<<120)-1) for n in (64,68))

with TemporaryDirectory() as tmp:
    f=Path(tmp)/"spectra.cc"; exe=Path(tmp)/"spectra"
    f.write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
    for K in (0,3,4):
        try:
            out=subprocess.check_output([str(exe),str(K)],text=True,timeout=82)
        except subprocess.TimeoutExpired:
            print("unfinished exact spectrum census for budget",K,flush=True)
            continue
        lines=out.splitlines()
        p,m,calls,sig=map(int,lines[0].split()[1:])
        assert p+m==comb(59,38)
        # A high-only W with t full triples aligns with at least 32-t
        # of A's indices: min(a,w)>=2a/3-max(2-w,0), sum a>=59,
        # and sum max(2-w,0)=8+t. The general upper limit is x=51.
        print("full triples per block",K or "unlimited","exact distinct local spectra",sig,
              "class joins",calls,"supports certified",p,"block-test misses",m,
              "exchange cutoff for every anchor on certified supports",
              min(51,32+3*K) if K else 51,flush=True)
        if m:
            words=list(map(int,lines[1].split()[1:]))
            H=[(4+t)<<(5*g+i) for g,w in enumerate(words) for i in range(5)
               for t in range(4) if (w>>(4*i+t))&1]
            assert min(H)>4 and len(H)==38
            print("miss representative: three copies of",H,"one each of 0,1,2,3,4;",
                  "unrestricted indexed (N64,N68)",verify(H),flush=True)
```
