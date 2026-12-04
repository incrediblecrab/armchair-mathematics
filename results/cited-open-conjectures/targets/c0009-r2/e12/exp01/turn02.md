```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import networkx as nx
import shutil
import subprocess

# Replay the ordering step for the unique eight-vertex-remainder graph.
G = nx.from_graph6_bytes(b"GiKc[g")
W = nx.Graph()
W.add_nodes_from(range(8))
W.add_edges_from((i, (i+d) % 8) for i in range(8) for d in (1, 4))
assert nx.is_isomorphic(G, W)
B = [sum(1 << j for j in range(32) if W.has_edge(i//4, j//4)) for i in range(32)]
e = sum(x.bit_count() for x in B)//2
tri = sum(bool((B[i] >> j) & (B[j] >> k) & (B[i] >> k) & 1)
          for i,j,k in combinations(range(32), 3))
assert (e, tri) == (192, 0)
print("eight-case: quotient is Wagner, four twins per class; blue edges", e,
      "blue triangles", tri, flush=True)

src = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using Clock = chrono::steady_clock;
Clock::time_point start;
int w[32], remn[8], redm[8];
int rr[33][32], leftcnt[33][8];
int Sm[255], Tm[255], nc;
int before[32][255], future[33][255];
unsigned long long nodes[33], passed[33], calls;
bool timed=false, found=false;
int deepest=0, bestword[32];
bool red(int x,int y){return (redm[x]>>y)&1;}

void dfs(int m,int used,int leftdef,int excess){
    if(found || timed)return;
    ++nodes[m];
    if(m>deepest){deepest=m;copy(w,w+m,bestword);}
    if(m==32){
        printf("FULL ORDER ");for(int i=0;i<32;++i)printf("%d",w[i]);
        puts("");found=true;return;
    }
    for(int c=0;c<8;++c){
        if(!remn[c] || (m==0 && c!=0))continue; // rotations
        if(m && !((used>>1)&1) && !((used>>7)&1) &&
           !((used>>2)&1) && !((used>>6)&1) &&
           !((used>>3)&1) && !((used>>5)&1) && c>4)continue; // reflection fixing 0
        if((++calls&1048575)==0 &&
           chrono::duration<double>(Clock::now()-start).count()>220){timed=true;return;}
        int L=1,X=excess;
        rr[m+1][m]=1;
        bool ok=true;
        for(int i=m-1;i>=0;--i){
            int x=rr[m][i],y=L;
            if(red(w[i],c)){
                X+=max(0,abs(x-y)-1);
                L=max(y,x+1);
                rr[m+1][i]=max(x,y+1);
                if(L>13 || rr[m+1][i]>13 || X+leftdef>4){ok=false;break;}
            }else rr[m+1][i]=x;
        }
        if(!ok)continue;
        int D=leftdef+min(13,m+1)-L;
        if(D+X>4)continue;
        // The two end blocks of length 16 have disjoint red-edge excesses.
        // In one direction the first block's excess + boundary deficits is <=2.
        if(m+1<=16 && D+X>2)continue;
        w[m]=c; --remn[c];
        for(int h=0;h<nc;++h){
            int a=Sm[h],b=Tm[h];
            before[m][h]=0;
            for(int j=0;j<8;++j)if(a>>j&1)before[m][h]+=leftcnt[m][j];
            future[m+1][h]=future[m][h]-((b>>c)&1);
        }
        // A red traversal starting at w[i] on [i,m] can be extended
        // outwards, alternating unused suffix vertices of T and earlier
        // prefix vertices of S, whenever S x T is completely red.
        for(int i=m;i>=0 && ok;--i)
            for(int h=0;h<nc;++h)if(Sm[h]>>w[i]&1){
                int more=min(2*future[m+1][h],2*before[i][h]+1);
                if(rr[m+1][i]+more>13){ok=false;break;}
            }
        if(ok){
            ++passed[m+1];
            for(int j=0;j<8;++j)leftcnt[m+1][j]=leftcnt[m][j]+(j==c);
            dfs(m+1,used|(1<<c),D,X);
        }
        ++remn[c];
        if(found || timed)return;
    }
}
int main(){
    for(int i=0;i<8;++i){
        remn[i]=4;
        for(int j=0;j<8;++j){
            int d=(j-i+8)%8;
            if(d!=1 && d!=4 && d!=7)redm[i]|=1<<j;
        }
    }
    for(int b=1;b<256;++b){
        int a=255;
        for(int i=0;i<8;++i)if(b>>i&1)a&=redm[i];
        if(!a)continue;
        int closed=255;for(int i=0;i<8;++i)if(a>>i&1)closed&=redm[i];
        if(closed==b){
            Sm[nc]=a;Tm[nc]=b;future[0][nc]=4*__builtin_popcount((unsigned)b);++nc;
        }
    }
    start=Clock::now();dfs(0,0,0,0);
    printf("eight-case ordering: %s; attempts %llu; maximum surviving prefix %d; example ",
           found?"witness":timed?"INCOMPLETE":"EXHAUSTED (no order)",calls,deepest);
    for(int i=0;i<deepest;++i)printf("%d",bestword[i]);
    printf("\naccepted prefixes by length:");
    for(int i=0;i<=deepest;++i)printf(" %llu",nodes[i]);
    puts("");
}
'''
cxx = shutil.which("g++") or shutil.which("clang++")
if cxx is None:
    print("No C++ compiler; ordering search not executed.")
else:
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"search"
        subprocess.run([cxx,"-x","c++","-","-std=c++17","-O3","-o",str(exe)],
                       input=src,text=True,check=True)
        line = subprocess.check_output([str(exe)],text=True)
        print(line, end="")
        if line.startswith("FULL ORDER "):
            w = tuple(map(int, line.splitlines()[0].split()[-1]))
            assert sorted(w)==sorted(i//4 for i in range(32))
            blue = lambda i,j: W.has_edge(w[i],w[j])
            mask = sum(int(blue(i,j))<<k for k,(i,j) in enumerate(combinations(range(32),2)))
            L = [[1]*32 for _ in w]
            R = [[1]*32 for _ in w]
            for d in range(1,32):
                for i in range(32-d):
                    j=i+d
                    x,y=R[i][j-1],L[i+1][j]
                    L[i][j],R[i][j]=(y,x) if blue(i,j) else (max(y,x+1),max(x,y+1))
            ranks = (max(map(max,L)),max(map(max,R)))
            triangles = sum(blue(i,j) and blue(i,k) and blue(j,k)
                            for i,j,k in combinations(range(32),3))
            assert max(ranks)<=13 and triangles==0
            print("COUNTEREXAMPLE:",hex(mask),"ranks",ranks,"blue triangles",triangles)
print("seven-vertex remainder not exhausted by this run.")
```
