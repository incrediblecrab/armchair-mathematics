```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U = uint64_t;
using M = uint16_t;
using A = array<U,8>;
using G = array<M,9>;
using T = array<int,3>;
constexpr int L=165;
vector<T> triples;
int ix[9][9][9], nc[10], dm[L], up[L], downidx[L];
A col[9], disj[L], forbidden[126][1024];
vector<array<int,5>> subsets;
vector<array<int,2>> pairs5;

int id(int a,int b,int c) { return ix[a][b][c]; }
bool bit(const A& a,int m) {return (a[m/64]>>(m%64))&1;}
void put(A& a,int m) { a[m/64] |= U(1)<<(m%64); }

void init() {
    for(int k=0;k<9;k++) {
        for(int j=0;j<=k;j++) for(int i=0;i<=j;i++) {
            T p={i,j,k};
            int d=triples.size();
            triples.push_back(p);
            do { ix[p[0]][p[1]][p[2]]=d; } while(next_permutation(p.begin(),p.end()));
            dm[d]=(1<<i)|(1<<j)|(1<<k);
        }
        nc[k+1]=triples.size();
    }
    for(int m=0;m<512;m++) {
        for(int i=0;i<9;i++) if(m>>i&1) put(col[i],m);
        for(int d=0;d<L;d++) if(!(m&dm[d])) put(disj[d],m);
    }
    for(int d=0;d<L;d++) {
        auto [i,j,k]=triples[d];
        auto f=[](int x){return x==7?8:x;};
        auto h=[](int x){return x==8?7:x;};
        up[d]=id(f(i),f(j),f(k));
        downidx[d]=id(h(i),h(j),h(k));
    }
    for(int i=0;i<5;i++) for(int j=i+1;j<5;j++) pairs5.push_back({i,j});
    for(int a=0;a<9;a++) for(int b=a+1;b<9;b++) for(int c=b+1;c<9;c++)
    for(int d=c+1;d<9;d++) for(int e=d+1;e<9;e++) subsets.push_back({a,b,c,d,e});
    array<int,6> p={0,1,2,3,4,5};
    do {
        if(p.front()>p.back()) continue;
        int ed[6]={};
        for(int i=1;i<6;i++) {
            ed[p[i-1]]|=1<<p[i]; ed[p[i]]|=1<<p[i-1];
        }
        int key=0;
        for(int i=0;i<10;i++) key|=((ed[pairs5[i][0]]>>pairs5[i][1])&1)<<i;
        for(int s=0;s<126;s++) {
            A x; x.fill(~U(0));
            for(int i=0;i<5;i++) for(int j=0;j<8;j++) {
                U c=col[subsets[s][i]][j];
                x[j]&=(ed[5]>>i&1)?c:~c;
            }
            for(int j=0;j<8;j++) forbidden[s][key][j]|=x[j];
        }
    } while(next_permutation(p.begin(),p.end()));
}
A legal(const G& g,int n) {
    A a{}; int words=1<<(n-6);
    fill_n(a.begin(),words,~U(0));
    for(int s=0;s<126;s++) {
        auto &v=subsets[s]; if(v[4]>=n) continue;
        int key=0;
        for(int i=0;i<10;i++) key|=((g[v[pairs5[i][0]]]>>v[pairs5[i][1]])&1)<<i;
        for(int j=0;j<words;j++) a[j]&=~forbidden[s][key][j];
    }
    return a;
}
G append(G g,int n,int m) {
    g[n]=m;
    for(int i=0;i<n;i++) if(m>>i&1) g[i]|=1<<n;
    return g;
}

struct Board {
    int n,a,b,e,words,N;
    bool alive=true;
    A all,ext;
    G cl;
    array<M,L> w{},next{},safe{},offs{};
    vector<uint8_t> moves;
    Board(G g,int n,int a=-1,int b=-1,int e=-1):
        n(n),a(a),b(b),e(e),words(1<<(n-6)),N(nc[n]),all(legal(g,n)),cl(g) {
        for(int i=0;i<n;i++) cl[i]|=1<<i;
        for(int i=0;i<N;i++) {
            auto [x,y,z]=triples[i]; offs[i]=moves.size();
            safe[i]=((1<<n)-1)&~(cl[x]|cl[y]|cl[z]);
            if(!safe[i]) continue;
            bool hit[L]={};
            for(int aa=cl[x];aa;aa&=aa-1) for(int bb=cl[y];bb;bb&=bb-1)
            for(int cc=cl[z];cc;cc&=cc-1)
                hit[id(__builtin_ctz(aa),__builtin_ctz(bb),__builtin_ctz(cc))]=true;
            for(int d=0;d<N;d++) if(hit[d]) moves.push_back(d);
        }
    }
};
vector<Board> bs;
int singleID[128],pairID[128][128][2];
U s0[L][2],s1[128][L][4];

bool existsBoard(int i) {return i>=0 && bs[i].alive;}
void conditionDomain(Board &B) {
    B.ext={};
    for(int m=0;m<(1<<B.n);m++) if(bit(B.all,m)) {
        int z=m&127;
        if(!existsBoard(singleID[z])) continue;
        if(B.n>=8 && !existsBoard(pairID[B.a][z][(m>>7)&1])) continue;
        if(B.n==9 && !existsBoard(pairID[B.b][z][m>>8])) continue;
        put(B.ext,m);
    }
}
void support() {
    fill_n(&s0[0][0],sizeof(s0)/sizeof(U),U(0));
    fill_n(&s1[0][0][0],sizeof(s1)/sizeof(U),U(0));
    for(auto &B:bs) if(B.alive) {
        if(B.n==8) {
            for(int d=0;d<nc[7];d++) if(B.w[d]&128)
                s0[d][B.a/64]|=U(1)<<(B.a%64);
        } else if(B.n==9) {
            int m=B.b+128*B.e, t=B.a+128*B.e;
            for(int d=0;d<nc[8];d++) {
                if(B.w[d]&256) s1[B.a][d][m/64]|=U(1)<<(m%64);
                if(B.w[up[d]]&128) s1[B.b][d][t/64]|=U(1)<<(t%64);
            }
        }
    }
}
void advance(Board &B) {
    M ready[L],nb[512]={};
    for(int k=0;k<B.n;k++) for(int m=0;m<(1<<k);m++)
        nb[m+(1<<k)]=nb[m]|B.cl[k];
    for(int d=0;d<B.N;d++) {
        int hi=0; U low=0;
        for(int j=0;j<B.words;j++) {
            U u=B.ext[j]&disj[d][j];
            // Only project when every current cop is retained. The candidate
            // reply is distinct from both extras even when their masks agree.
            if(!(dm[d]&384)) u&=s0[d][j&1];
            if(B.n>=8 && !(dm[d]&256)) u&=s1[B.a][d][j&3];
            if(B.n==9 && !(dm[d]&128)) u&=s1[B.b][downidx[d]][(j&1)|((j>>1)&2)];
            if(u) { low|=u; hi|=j*64; }
        }
        for(int k=0;k<6;k++) if(low&col[k][0]) hi|=1<<k;
        ready[d]=nb[B.w[d]]|hi;
    }
    for(int i=0;i<B.N;i++) {
        int v=B.w[i];
        if(v) {
            int end=(i+1==B.N)?B.moves.size():B.offs[i+1];
            for(int j=B.offs[i];j<end && v;j++) v&=ready[B.moves[j]];
        }
        B.next[i]=v;
    }
}
void run(G g,int t,int depth) {
    bs.clear(); fill_n(singleID,128,-1);
    for(auto &arr:pairID) for(auto &row:arr) row[0]=row[1]=-1;
    g=append(g,6,t);
    bs.emplace_back(g,7);
    for(int a=0;a<128;a++) if(bit(bs[0].all,a)) {
        singleID[a]=bs.size(); bs.emplace_back(append(g,7,a),8,a);
    }
    for(int a=0;a<128;a++) if(singleID[a]>=0) {
        G h=append(g,7,a);
        for(int b=a;b<128;b++) for(int e=0;e<2;e++) {
            int m=b+128*e;
            if(!bit(bs[singleID[a]].all,m)) continue;
            assert(singleID[b]>=0);
            pairID[a][b][e]=pairID[b][a][e]=bs.size();
            bs.emplace_back(append(h,8,m),9,a,b,e);
        }
    }
    int r1=id(1,2,3),r2=id(0,1,3);
    auto holds=[&](Board &B){return (B.w[r1]&32) && (B.w[r2]&64);};
    for(int round=1;;round++) {
        int na=0,nb=0;
        for(auto &B:bs) if(B.alive) {
            if(B.n==9 && (!existsBoard(singleID[B.a]) || !existsBoard(singleID[B.b]))) {
                B.alive=false; continue;
            }
            na+=B.n==8; nb+=B.n==9;
        }
        for(auto &B:bs) if(B.alive) {conditionDomain(B); B.w=B.safe;}
        printf("t=%d pass=%d singleton=%d pair=%d",t,round,na,nb); fflush(stdout);
        for(int j=1;j<=depth;j++) {
            support();
            for(auto &B:bs) if(B.alive) advance(B);
            for(auto &B:bs) if(B.alive) B.w.swap(B.next);
            if(!holds(bs[0])) {
                printf(" JOINT EXCLUDED at level %d (root bits %d,%d)\n",j,
                       !!(bs[0].w[r1]&32),!!(bs[0].w[r2]&64)); return;
            }
        }
        int da=0,db=0;
        for(auto &B:bs) if(B.alive && !holds(B)) {
            B.alive=false; da+=B.n==8; db+=B.n==9;
        }
        printf(" removed=%d,%d\n",da,db); fflush(stdout);
        if(!da && !db) { puts("joint unresolved"); return; }
    }
}
int main() {
    init(); bs.reserve(10000); G g{};
    for(int i=0;i<6;i++) g[i]=(1<<((i+1)%6))|(1<<((i+5)%6));
    auto x=legal(g,6);
    vector<int> first;
    for(int m=0;m<64;m++) if(bit(x,m) && (m&32) && !(m&11)) first.push_back(m);
    assert((first==vector<int>{36,52}));
    run(g,52,5); run(g,36,11);
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
assert compiler, "no C++ compiler for the bit-parallel audit"
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d) / "audit")
    subprocess.run([compiler, "-std=c++17", "-O3", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    subprocess.run([exe], check=True)
```
