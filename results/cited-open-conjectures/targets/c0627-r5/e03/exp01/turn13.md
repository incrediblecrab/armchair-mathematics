```python
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Seek a genuinely short universal cutoff for mixed anchors. For every
# high support, minimize the TOTAL number of fully used triples in a
# blockwise 68-term witness, rather than imposing the same cap per block.
# A witness using t full triples costs any anchor at most 32+t removals.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using Cost=array<uint8_t,61>;
constexpr int INF=100;
struct DP{U v[21][64]{};};
struct Atom{Cost c; unsigned word; int score;};
struct Node{Cost upper; int l=-1,r=-1,rep;};
struct Tree{vector<Atom> atoms;vector<Node> ns;};
map<Cost,unsigned> uniq[2][21];
Tree trees[2][21];
int pred[4][4][64];
void dfs(int i,int h,unsigned word,const DP& d){
    if(i==20){
        Cost c;c.fill(INF);U done=0;
        for(int k=0;k<=h;k++){
            U z=d.v[k][0]&~done;done|=z;
            while(z){int l=__builtin_ctzll(z);z&=z-1;c[l]=k;}
        }
        uniq[0][h].emplace(c,word);
        if(!(word&1))uniq[1][h].emplace(c,word);
        return;
    }
    DP yes;
    int t=i&3;
    if(t==3){
        DP no;
        for(int k=0;k<=h;k++)for(int s=0;s<16;s++)no.v[k][s]=d.v[k][4*s];
        dfs(i+1,h,word,no);
    }else dfs(i+1,h,word,d);
    for(int k=0;k<=h+1;k++)for(int s=0;s<(t==3?16:64);s++){
        int r=t==3?4*s:s;
        const U* p=d.v[min(k,h)];
        U z=p[r]|(p[pred[t][1][r]]<<1)|(p[pred[t][2][r]]<<2);
        if(k)z|=d.v[k-1][pred[t][3][r]]<<3;
        yes.v[k][s]=z;
    }
    dfs(i+1,h+1,word|(1u<<i),yes);
}
int build(Tree& t,int l,int r){
    int id=t.ns.size();
    Node p{};Cost lower;lower.fill(INF);p.rep=l;
    for(int i=l;i<r;i++)for(int j=0;j<=60;j++){
        p.upper[j]=max(p.upper[j],t.atoms[i].c[j]);
        lower[j]=min(lower[j],t.atoms[i].c[j]);
    }
    t.ns.push_back(p);
    if(l+1<r){
        int pick=0;
        for(int j=1;j<=60;j++)
            if(p.upper[j]-lower[j]>p.upper[pick]-lower[pick])pick=j;
        int m=(l+r)/2;
        nth_element(t.atoms.begin()+l,t.atoms.begin()+m,t.atoms.begin()+r,
                    [pick](const Atom& a,const Atom& b){return a.c[pick]<b.c[pick];});
        int a=build(t,l,m),b=build(t,m,r);
        t.ns[id].l=a;t.ns[id].r=b;
    }
    return id;
}
int optimum(const Cost& a,const Cost& b,const Cost& c,int cutoff=-1){
    int best=INF;
    for(int i=0;i<=60;i++)if(a[i]<best){
        for(int j=max(0,8-i);j<=min(60,68-i);j++)
            best=min(best,int(a[i]+b[j]+c[68-i-j]));
        if(best<=cutoff)break;
    }
    return best;
}
int mx=-1,uncertain=-1;
array<unsigned,3> example{};
uint64_t visits=0;
void join(array<Tree*,3> ts,array<int,3> ids){
    visits++;
    auto &a=ts[0]->ns[ids[0]],&b=ts[1]->ns[ids[1]],&c=ts[2]->ns[ids[2]];
    int u=optimum(a.upper,b.upper,c.upper,mx);
    if(u<=mx)return;
    const auto &ca=ts[0]->atoms[a.rep],&cb=ts[1]->atoms[b.rep],&cc=ts[2]->atoms[c.rep];
    int v=optimum(ca.c,cb.c,cc.c);
    if(v>mx){mx=v;example={ca.word,cb.word,cc.word};}
    if(mx>=u)return;
    if(visits>12000000){uncertain=max(uncertain,u);return;}
    int k=-1,best=-1;
    for(int i=0;i<3;i++){
        auto &p=ts[i]->ns[ids[i]];
        if(p.l<0)continue;
        int s=0;
        for(int j=0;j<=60;j++)
            s+=abs(ts[i]->ns[p.l].upper[j]-ts[i]->ns[p.r].upper[j]);
        if(s>best){best=s;k=i;}
    }
    assert(k>=0);
    auto &p=ts[k]->ns[ids[k]];
    ids[k]=p.l;join(ts,ids);
    ids[k]=p.r;join(ts,ids);
}
int main(){
    for(int t=0;t<4;t++)for(int m=0;m<4;m++)for(int s=0;s<64;s++){
        int p=0;for(int j=0;j<3;j++)
            p|=((((s>>(2*j))&3)-m*(((4+t)>>j)&1)+4)&3)<<(2*j);
        pred[t][m][s]=p;
    }
    DP d;d.v[0][0]=1;dfs(0,0,0,d);
    int sig=0,kept=0,maxk=0;
    for(int low=0;low<2;low++)for(int h=0;h<=20;h++){
        vector<Atom> es;
        for(auto& kv:uniq[low][h])
            es.push_back({kv.first,kv.second,accumulate(kv.first.begin(),kv.first.end(),0)});
        sig+=es.size();auto& t=trees[low][h];
        sort(es.begin(),es.end(),[](auto& a,auto& b){return a.score>b.score;});
        for(auto& cand:es){
            // Keeping only componentwise HARDER representatives is exact
            // for a maximum of a monotone function of the three spectra.
            bool dominated=false;
            for(auto& p:t.atoms){
                bool ok=true;
                for(int j=0;j<=3*h;j++)if(p.c[j]<cand.c[j]){ok=false;break;}
                if(ok){dominated=true;break;}
            }
            if(!dominated)t.atoms.push_back(cand);
        }
        int z=t.atoms.size();kept+=z;maxk=max(maxk,z);
        if(z)build(t,0,z);
    }
    cout<<"distinct density/spectrum classes "<<sig<<" maximal "<<kept
        <<" largest antichain "<<maxk<<endl;
    for(int a=0;a<=19;a++)for(int b=0;b<=20;b++){
        int c=38-a-b;if(c<0||c>20)continue;
        join({&trees[1][a],&trees[0][b],&trees[0][c]},{0,0,0});
    }
    cout<<"BOUNDS "<<mx<<" "<<max(mx,uncertain)<<" "<<visits<<endl;
    cout<<"WORDS "<<example[0]<<" "<<example[1]<<" "<<example[2]<<endl;
}
'''
with TemporaryDirectory() as tmp:
    f=Path(tmp)/"totalcost.cc"; exe=Path(tmp)/"totalcost"
    f.write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
    try:
        out=subprocess.check_output([str(exe)],text=True,timeout=264)
    except subprocess.TimeoutExpired as e:
        print("Minimax refinement unfinished; no new universal cutoff.",
              (e.stdout or b"").decode(),flush=True)
    else:
        print(out,end="")
        lines=out.splitlines()
        lo,hi,calls=map(int,lines[-2].split()[1:])
        words=list(map(int,lines[-1].split()[1:]))
        H=tuple((4+t)<<(5*g+i) for g,w in enumerate(words) for i in range(5)
                for t in range(4) if (w>>(4*i+t))&1)
        assert len(H)==38 and min(H)>4
        # Independently reproduce the extremal support's exact cost spectrum
        # with dictionary DP over actual masks and multiplicities.
        def block_cost(V):
            states={(0,0):0}
            for v in V:
                nxt={}
                for (s,n),k in states.items():
                    z=s
                    for m in range(4):
                        key=z,n+m
                        nxt[key]=min(nxt.get(key,100),k+(m==3))
                        z=z^v^(((z&v)&((1<<17)-1))<<17)
                states=nxt
                # A coordinate no later type touches must now be zero.
                rem=0
                for w in V:
                    if w>v:rem|=w
                states={(s,n):k for (s,n),k in states.items() if not (s&~(rem|(rem<<17)))}
            return {n:k for (s,n),k in states.items() if not s}
        cs=[block_cost(tuple(v for v in H if (v.bit_length()-3)//5==g)) for g in range(3)]
        best=min((ka+kb+cs[2][68-i-j],i,j,68-i-j) for i,ka in cs[0].items()
                 for j,kb in cs[1].items() if 68-i-j in cs[2])
        assert best[0]==lo
        print("extremal support tripled masks",H,"block optimum and lengths",best)
        pred=[[sum(((((s>>(2*i))&3)-((t>>(2-i))&1))%4)<<(2*i)
                   for i in range(3)) for s in range(64)] for t in range(8)]
        d=[1]+[0]*63
        for j in reversed(range(17)):
            for v in H*3+tuple(range(5)):
                if max(v.bit_length()-1,0)==j:
                    d=[u+(d[p]<<120) for u,p in zip(d,pred[(v<<2)>>j])]
            d=d[::4]+[0]*48
        print("unrestricted indexed N68 with singleton masks 0,1,2,3,4:",
              (d[0]>>(68*120))&((1<<120)-1))
        print("universal removal cutoff",min(51,32+hi),"for all",comb(59,38),
              "supports and arbitrary five additional terms")
```
