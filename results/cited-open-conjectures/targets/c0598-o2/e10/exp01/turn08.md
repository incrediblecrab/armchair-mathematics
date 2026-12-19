```python
from pathlib import Path
from itertools import combinations, product
import subprocess, tempfile

work = Path(tempfile.mkdtemp(prefix="p6-reply-census-"))
src = work / "census.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using G=array<int,16>;
int lo(int m){return __builtin_ctz((unsigned)m);}
int pc(int m){return __builtin_popcount((unsigned)m);}
void edge(G&g,int a,int b){g[a]|=1<<b;g[b]|=1<<a;}
bool path(const G&g,int u,int allowed,int left){
    int nb=g[u]&allowed;
    if(left==1)return nb;
    for(int z=nb;z;z&=z-1)
        if(path(g,lo(z),allowed&~g[u],left-1))return true;
    return false;
}
bool p6(const G&g,int n){
    int f=(1<<n)-1;
    for(int u=0;u<n;++u)if(path(g,u,f^(1<<u),5))return true;
    return false;
}
struct Enumerator{
    int D,n,B,J,Y,U,full,nr;
    array<int,4> sizes;
    array<int,5> start;
    array<int,16> color{},opt{};
    set<G> seen;
    ostream& out;
    long long leaves=0;
    Enumerator(int d,int b,int j,int y,int u,ostream&o):
        D(d),n(4+b+j+y+u),sizes{b,j,y,u},out(o){
        start[0]=4;
        for(int k=0;k<4;++k){
            start[k+1]=start[k]+sizes[k];
            for(int w=start[k];w<start[k+1];++w)color[w]=k;
        }
        auto mask=[&](int k){return ((1<<sizes[k])-1)<<start[k];};
        B=mask(0);J=mask(1);Y=mask(2);U=mask(3);
        full=(1<<n)-1;nr=(1<<3)|B|J|Y|U;
    }
    bool dead(const G&g){
        // A covering first move stays covering when optional edges are added.
        int p0=g[0]|1,p1=g[1]|2,p2=g[2]|4;
        for(int a=p0;a;a&=a-1){
            int k=nr&~(g[lo(a)]|(a&-a));
            for(int b=p1;b;b&=b-1){
                int l=k&~(g[lo(b)]|(b&-b));
                for(int c=p2;c;c&=c-1)
                    if(!(l&~(g[lo(c)]|(c&-c))))return true;
            }
        }
        return false;
    }
    G canonical(const G&g){
        array<int,16> pi{};
        for(int z=0;z<n;++z)pi[z]=z;
        G best=g;
        for(;;){
            G h{};
            for(int z=0;z<n;++z)
                for(int w=g[z];w;w&=w-1)h[pi[z]]|=1<<pi[lo(w)];
            if(h<best)best=h;
            int k=0;
            while(k<4&&!next_permutation(pi.begin()+start[k],pi.begin()+start[k+1]))++k;
            if(k==4)return best;
        }
    }
    void rec(const G&g,int w){
        if(w==n){
            ++leaves;
            G h=canonical(g);
            if(seen.insert(h).second){
                out<<D;
                for(int z:sizes)out<<" "<<z;
                for(int a=0;a<n;++a)out<<" "<<h[a];
                out<<"\n";
            }
            return;
        }
        int k=color[w],prior=(1<<start[k])-1;
        // Every orbit has a labeling sorted within each color by the
        // adjacency signature into earlier colors (label them in order).
        int lower=w==start[k]?0:(g[w-1]&prior);
        int available=opt[w];
        for(int z=available;z;z&=z-1)
            if(pc(g[lo(z)])==D)available^=z&-z;
        for(int s=available;;s=(s-1)&available){
            if(((g[w]|s)&prior)>=lower && pc(g[w])+pc(s)<=D){
                G h=g;
                for(int z=s;z;z&=z-1)edge(h,w,lo(z));
                // Only the prefix is fully specified. Never prune on a
                // path involving a future vertex with undecided chords.
                if(!dead(h)&&!p6(h,w+1))rec(h,w+1);
            }
            if(!s)break;
        }
    }
    void run(){
        G g{};edge(g,0,1);edge(g,1,2);
        for(int w=4;w<n;++w){
            edge(g,3,w);
            int k=color[w];
            if(k<3)edge(g,2-k,w);
            if(k==3)for(int z=B;z;z&=z-1)edge(g,lo(z),w);
            int earlier=((1<<w)-1)&~15;
            opt[w]=earlier & ~(k==3?B:0);
            if(k==1||k==2)opt[w]|=4;
            if(k==2)opt[w]|=2;
        }
        for(int w=0;w<n;++w)if(pc(g[w])>D)return;
        if(!dead(g))rec(g,4);
    }
};
int main(int argc,char**argv){
    int D=stoi(argv[1]);ofstream out(argv[2]);
    for(int b=2;b<=D-2;++b)for(int j=1;j<=D-b-1;++j)
    for(int y=1;y<=D-b-j;++y)for(int u=0;u<=D-b-j-y;++u){
        Enumerator e(D,b,j,y,u,out);e.run();
        if(!e.seen.empty())cout<<"D,b,j,y,u,one-move orbits: "
            <<D<<" "<<b<<" "<<j<<" "<<y<<" "<<u<<" "<<e.seen.size()<<"\n";
    }
}
''')
exe = work / "census"
subprocess.run(["g++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
for d in (6,7):
    f = work / f"stars{d}.txt"
    p = subprocess.run([str(exe),str(d),str(f)],check=True,
                       capture_output=True,text=True,timeout=140)
    print(p.stdout, end="")
    print("degree bound",d,"total rooted star orbits",len(f.read_text().splitlines()),flush=True)

# Produce literal two-move certificates for the degree-six branch. The
# only unknown second replies could be vertices outside the displayed star.
# Allow every individually legal outside row at once, ignoring compatibility.
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z

def legal_rows(g,d):
    n=len(g)
    cap=sum(1<<u for u in range(n) if u!=3 and g[u].bit_count()<d)
    # An induced P6 containing the new vertex is detected by deleting it:
    # enumerate all five old vertices and compare to the path definition.
    rows=[]
    for m in range(1,1<<n):
        if m&~cap or m.bit_count()>d:
            continue
        h=[s|((m>>u&1)<<n) for u,s in enumerate(g)]+[m]
        for W in combinations(range(n),5):
            S=(1<<n)|sum(1<<u for u in W)
            deg=sorted((h[u]&S).bit_count() for u in (*W,n))
            if deg!=[1,1,2,2,2,2]:
                continue
            q=1<<n
            while True:
                k=q
                for u in bits(q):
                    k|=h[u]&S
                if k==q:
                    break
                q=k
            if q==S:
                break
        else:
            rows.append(m)
    return rows

def certificate(g,d):
    P=[m|1<<u for u,m in enumerate(g)]
    rows=legal_rows(g,d)
    def moves(C):
        return sorted({tuple(sorted(z)) for z in product(*(bits(P[u]) for u in C))})
    def inside(C,u):
        return P[u]&~(P[C[0]]|P[C[1]]|P[C[2]])
    for C in moves((0,1,2)):
        replies=list(bits(inside(C,3)))
        second=[]
        for w in replies:
            for E in moves(C):
                occ=sum(1<<z for z in set(E))
                if not inside(E,w) and not any(m>>w&1 and not(m&occ) for m in rows):
                    second.append((w,E))
                    break
            else:
                break
        if len(second)==len(replies):
            return len(rows),C,second
    raise AssertionError("survives the two-move relaxation")

lines = (work/"stars6.txt").read_text().splitlines()
assert len(lines)==4
for line in lines:
    d,b,j,y,u,*g=map(int,line.split())
    print("adjacency masks; #row types, first move, (robber reply, second move):",
          g,certificate(g,d))
print("workspace",work)
```
