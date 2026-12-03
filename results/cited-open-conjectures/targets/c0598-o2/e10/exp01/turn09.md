```python
from pathlib import Path
import tempfile, subprocess

work = Path(tempfile.mkdtemp(prefix="p6-star-game-"))
src = work / "game.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using G=array<int,16>;
int pc(int m){return __builtin_popcount((unsigned)m);}
int lo(int m){return __builtin_ctz((unsigned)m);}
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
struct Census{
    int D,n,B,J,Y,U,nr;
    array<int,5> s;
    array<int,16> color{},opt{};
    set<G> stars;
    Census(int d,int b,int j,int y,int u):D(d),n(4+b+j+y+u),s{4,4+b,4+b+j,4+b+j+y,n}{
        auto mask=[&](int k){return (1<<s[k+1])-(1<<s[k]);};
        B=mask(0);J=mask(1);Y=mask(2);U=mask(3);nr=(1<<n)-8;
        G g{};edge(g,0,1);edge(g,1,2);
        for(int k=0;k<4;++k)for(int w=s[k];w<s[k+1];++w){
            color[w]=k;edge(g,3,w);
            if(k<3)edge(g,2-k,w);
            if(k==3)for(int z=B;z;z&=z-1)edge(g,lo(z),w);
            opt[w]=((1<<w)-16)&~(k==3?B:0);
            if(k==1||k==2)opt[w]|=4;
            if(k==2)opt[w]|=2;
        }
        for(int w=0;w<n;++w)if(pc(g[w])>D)return;
        if(!covered(g))rec(g,4);
    }
    bool covered(const G&g){
        for(int a=g[0]|1;a;a&=a-1)for(int b=g[1]|2;b;b&=b-1){
            int left=nr&~(g[lo(a)]|(a&-a)|g[lo(b)]|(b&-b));
            for(int c=g[2]|4;c;c&=c-1)if(!(left&~(g[lo(c)]|(c&-c))))return true;
        }
        return false;
    }
    void rec(const G&g,int w){
        if(w==n){
            array<int,16> pi{};
            for(int a=0;a<n;++a)pi[a]=a;
            G best=g;
            for(;;){
                G h{};
                for(int a=0;a<n;++a)for(int z=g[a];z;z&=z-1)
                    h[pi[a]]|=1<<pi[lo(z)];
                best=min(best,h);
                int k=0;
                while(k<4&&!next_permutation(pi.begin()+s[k],pi.begin()+s[k+1]))++k;
                if(k==4)break;
            }
            stars.insert(best);return;
        }
        int prior=(1<<s[color[w]])-1;
        int lower=w==s[color[w]]?0:g[w-1]&prior;
        int av=opt[w];
        for(int z=av;z;z&=z-1)if(pc(g[lo(z)])>=D)av^=z&-z;
        for(int m=av;;m=(m-1)&av){
            if(((g[w]|m)&prior)>=lower&&pc(g[w])+pc(m)<=D){
                G h=g;
                for(int z=m;z;z&=z-1)edge(h,w,lo(z));
                if(!covered(h)&&!p6(h,w+1))rec(h,w+1);
            }
            if(!m)break;
        }
    }
};
struct Game{
    int n,full,start;
    vector<int>P,occ,safe;
    vector<vector<int>> moves;
    Game(const G&g,int N):n(N),full((1<<n)-1),P(n){
        int ix[16][16][16]={};
        vector<array<int,3>> triples;
        for(int a=0;a<n;++a)P[a]=g[a]|1<<a;
        for(int a=0;a<n;++a)for(int b=a;b<n;++b)for(int c=b;c<n;++c){
            ix[a][b][c]=triples.size();triples.push_back({a,b,c});
            occ.push_back(1<<a|1<<b|1<<c);
            safe.push_back(full&~(P[a]|P[b]|P[c]));
        }
        start=ix[0][1][2];
        for(auto [a,b,c]:triples){
            vector<int>M;
            for(int x=P[a];x;x&=x-1)for(int y=P[b];y;y&=y-1)for(int z=P[c];z;z&=z-1){
                array<int,3>d{lo(x),lo(y),lo(z)};sort(d.begin(),d.end());
                M.push_back(ix[d[0]][d[1]][d[2]]);
            }
            sort(M.begin(),M.end());M.erase(unique(M.begin(),M.end()),M.end());
            moves.push_back(M);
        }
    }
    int horizon(const vector<int>&rows){
        int K=occ.size();
        vector<int> out(K),R=safe,F(K),reply(K);
        for(int d=0;d<K;++d)for(int m:rows)if(!(m&occ[d]))out[d]|=m;
        for(int h=1;;++h){
            for(int d=0;d<K;++d){
                int z=out[d];
                for(int u=R[d];u;u&=u-1)z|=P[lo(u)];
                reply[d]=z;
            }
            for(int k=0;k<K;++k){
                int z=R[k];for(int d:moves[k]){z&=reply[d];if(!z)break;}
                F[k]=z;
            }
            if(!(F[start]&8))return h;
            if(R==F)return -1;
            R.swap(F);
        }
    }
};
int main(int argc,char**argv){
    ofstream output(argv[1]);
    for(int D:{6,7}){
        map<pair<int,int>,int> counts;
        int census=0;
        for(int b=2;b<D;++b)for(int j=1;j<=D-b-1;++j)
        for(int y=1;y<=D-b-j;++y)for(int u=0;u<=D-b-j-y;++u){
            Census L(D,b,j,y,u);
            for(const G&g:L.stars){
                ++census;
                int n=L.n,H=4|8|L.B|L.J|L.U;
                Game game(g,n);
                vector<int> freeRows,degreeRows;
                int saturated=0;
                for(int w=0;w<n;++w)if(pc(g[w])==D)saturated|=1<<w;
                for(int m=1;m<(1<<n);++m){
                    if(m&8)continue; // the displayed star contains ALL of N(r)
                    G h=g;
                    for(int z=m;z;z&=z-1)edge(h,n,lo(z));
                    if(p6(h,n+1))continue;
                    freeRows.push_back(m);
                    if(!(m&saturated)&&pc(m)<=D)degreeRows.push_back(m);
                }
                int hfree=game.horizon(freeRows);
                int hdeg=game.horizon(degreeRows);
                ++counts[{-2,hfree}];++counts[{-1,hdeg}];
                for(int t=1;t<D;++t){
                    int fixedX=1+j,knownOther=1+pc(g[1]&L.Y);
                    if(t<fixedX||t+knownOther>D)continue;
                    vector<int> rows;
                    for(int m:degreeRows){
                        // If adjacent to x but not v, touching any star
                        // vertex of H guarantees membership in H, hence X.
                        bool inX=(m&3)==2 && (m&H);
                        bool otherXNeighbor=(m&3)==3;
                        if(inX&&t==fixedX)continue;
                        if(otherXNeighbor&&t+knownOther==D)continue;
                        // Ambiguous rows are allowed, not silently assigned.
                        rows.push_back(m);
                    }
                    int h=game.horizon(rows);
                    ++counts[{t,h}];
                    if(h<0){
                        output<<D<<" "<<t<<" "<<b<<" "<<j<<" "<<y<<" "<<u;
                        for(int a=0;a<n;++a)output<<" "<<g[a];
                        output<<"\n";
                    }
                }
            }
        }
        assert(census==(D==6?4:186));
        cout<<"D="<<D<<" distinct rooted one-move stars="<<census<<"\n";
        for(int t=-2;t<D;++t)if(t){
            cout<<(t==-2?"no row degree bounds":t==-1?"with row degree bounds":"|X|="+to_string(t))
                <<" :";
            int total=0;
            for(auto [key,k]:counts)if(key.first==t){
                cout<<" "<<(key.second<0?"forever":to_string(key.second))<<"="<<k;
                total+=k;
            }
            cout<<"  total="<<total<<"\n";
        }
    }
}
''')
exe = work / "game"
subprocess.run(["g++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
out = work / "survivors.txt"
print(subprocess.run([str(exe),str(out)],check=True,capture_output=True,
                     text=True,timeout=245).stdout)
print("Histogram key = first impossible safe-reply horizon; forever = fixed point with any safe outside arrival awarded an immediate robber win.")
print("Survivor file",out,"; first three records:",out.read_text().splitlines()[:3])
```
