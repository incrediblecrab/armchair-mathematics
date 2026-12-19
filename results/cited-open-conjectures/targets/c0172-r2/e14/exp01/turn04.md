```python
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Tri=array<int,3>;
using Bits=uint64_t;
struct Sphere{int n; vector<Tri> f;};
struct Rot{
    int d[12]{}, cyc[12][12]{}, pos[12][12]{};
    Rot(const Sphere& s){
        int next[12][12];
        for(auto& row:next) fill(row,row+12,-1);
        for(Tri f:s.f) for(int j=0;j<3;j++){
            int v=f[j], a=f[(j+1)%3], b=f[(j+2)%3];
            assert(next[v][a]<0); next[v][a]=b; d[v]++;
        }
        for(int v=0;v<s.n;v++){
            int a=0; while(next[v][a]<0) ++a;
            int first=a;
            for(int j=0;j<d[v];j++){
                assert(j==0 || a!=first);
                cyc[v][j]=a; pos[v][a]=j; a=next[v][a]; assert(a>=0);
            }
            assert(a==first);
        }
    }
};
string canon(const Sphere& s){
    Rot r(s); int typ=1000;
    for(int v=0;v<s.n;v++) for(int j=0;j<r.d[v];j++)
        typ=min(typ,16*r.d[v]+r.d[r.cyc[v][j]]);
    string best;
    for(int v=0;v<s.n;v++) for(int j=0;j<r.d[v];j++)
        if(16*r.d[v]+r.d[r.cyc[v][j]]==typ) for(int dir:{1,-1}){
            int id[12], q[12], start[12], end=1;
            fill(id,id+12,-1); id[v]=0; q[0]=v; start[v]=j;
            string code; code.reserve(80);
            for(int t=0;t<end;t++){
                int u=q[t], k=start[u]; code.push_back(r.d[u]);
                for(int l=0;l<r.d[u];l++){
                    int w=r.cyc[u][k];
                    if(id[w]<0){
                        id[w]=end; q[end++]=w; start[w]=r.pos[w][u];
                    }
                    code.push_back(id[w]);
                    k+=dir; if(k<0) k+=r.d[u]; if(k==r.d[u]) k=0;
                }
            }
            assert(end==s.n);
            if(best.empty() || code<best) best=code;
        }
    return best;
}
vector<Sphere> grow(const vector<Sphere>& old){
    unordered_set<string> seen; vector<Sphere> out;
    for(const Sphere& s:old){
        Rot r(s);
        for(int v=0;v<s.n;v++) for(int lo=0;lo<r.d[v];lo++)
        for(int hi=lo+1;hi<r.d[v];hi++){
            Sphere g=s; int h=g.n++;
            for(Tri& f:g.f) for(int j=0;j<3;j++) if(f[j]==v){
                int k=r.pos[v][f[(j+1)%3]];
                if(lo<=k && k<hi) f[j]=h;
                break;
            }
            g.f.push_back({v,r.cyc[v][lo],h});
            g.f.push_back({v,h,r.cyc[v][hi]});
            if(seen.insert(canon(g)).second) out.push_back(move(g));
        }
    }
    return out;
}
void generate(){
    vector<Sphere> spheres={{4,{{0,1,2},{0,3,1},{0,2,3},{1,3,2}}}};
    int expected[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595};
    for(int n=5;n<=12;n++){
        spheres=grow(spheres); assert(int(spheres.size())==expected[n]);
    }
    set<string> disks;
    int apices=0;
    for(const Sphere& s:spheres){
        Rot r(s);
        for(int v=0;v<12;v++) if(r.d[v]==8){
            ++apices;
            for(int start=0;start<8;start++) for(int dir:{-1,1}){
                int id[12]; fill(id,id+12,-1);
                for(int j=0;j<8;j++) id[r.cyc[v][(start+dir*j+8)%8]]=j;
                vector<int> hubs;
                for(int u=0;u<12;u++) if(u!=v && id[u]<0) hubs.push_back(u);
                assert(hubs.size()==3);
                string best;
                do{
                    for(int i=0;i<3;i++) id[hubs[i]]=8+i;
                    vector<Tri> fs;
                    for(Tri f:s.f) if(find(f.begin(),f.end(),v)==f.end()){
                        for(int& a:f) a=id[a];
                        sort(f.begin(),f.end()); fs.push_back(f);
                    }
                    assert(fs.size()==12); sort(fs.begin(),fs.end());
                    string key;
                    for(Tri f:fs) for(int a:f) key.push_back(a);
                    if(best.empty() || key<best) best=key;
                }while(next_permutation(hubs.begin(),hubs.end()));
                disks.insert(best);
            }
        }
    }
    ofstream out("disks.bin",ios::binary);
    for(const string& key:disks){
        bool e[11][11]{};
        for(int i=0;i<36;i+=3) for(int j=i;j<i+3;j++) for(int k=j+1;k<i+3;k++)
            e[int(key[j])][int(key[k])]=true;
        int p=e[8][9]+e[8][10]+e[9][10];
        if(!p || e[1][6] || e[1][7] || e[2][6] || e[3][5] || e[3][6]) continue;
        out.put(p); out.write(key.data(),36);
    }
    assert(apices==5237 && out.good());
}
static unsigned char deficient[2048][2048];
static Bits sub[64];
static long long hist[4][33], diskmin[4][33], sole[4][32];
struct Example{int count=33, mark=0; string key, words;} ex[4];
void cover(){
    string words[32]; ifstream wf("words.txt");
    for(int w=0;w<32;w++){
        wf>>words[w]; assert(words[w].size()==8);
        for(int h=0;h<64;h++){
            int color[11], seen[2048]{}, t=64*w+h;
            for(int j=0;j<8;j++) color[j]=words[w][j]-'0';
            for(int j=0;j<3;j++) color[8+j]=(h>>(2*j))&3;
            for(int m=1;m<2048;m++){
                seen[m]=seen[m&(m-1)] | (1<<color[__builtin_ctz(m)]);
                deficient[m][t]=__builtin_popcount((unsigned)seen[m])<3;
            }
        }
    }
    for(int r=0;r<64;r++) for(int m=r;;m=(m-1)&r){
        sub[r] |= Bits(1)<<m; if(!m) break;
    }
    ifstream in("disks.bin",ios::binary);
    char row[37]; int nd[4]{};
    while(in.read(row,37)){
        int p=row[0]; assert(p>=1 && p<=3); nd[p]++;
        int nb[11]{}, inc[3]{}; uint16_t rain[2048]{};
        for(int i=0;i<12;i++){
            int m=0; for(int j=0;j<3;j++) m |= 1<<row[1+3*i+j];
            assert(__builtin_popcount((unsigned)m)==3);
            for(int v=0;v<11;v++) if(m&(1<<v)){
                nb[v] |= m^(1<<v);
                if(v>=8) inc[v-8] |= 1<<i;
            }
            for(int t=0;t<2048;t++) rain[t] |= (1-deficient[m][t])<<i;
        }
        for(int v=8;v<11;v++) assert(__builtin_popcount((unsigned)nb[v])>=3);
        Bits ok[8][64];
        for(int hi=0;hi<64;hi++){
            Bits hit[3];
            for(int j=0;j<3;j++)
                hit[j]=((inc[j]>>6)&hi) ? ~Bits(0) : ~sub[63^(inc[j]&63)];
            ok[0][hi]=~Bits(0);
            for(int d=1;d<8;d++) ok[d][hi]=ok[d&(d-1)][hi]&hit[__builtin_ctz(d)];
        }
        Bits wc[32][64]{};
        for(int t=0;t<2048;t++){
            int d=deficient[nb[8]][t] | (deficient[nb[9]][t]<<1) | (deficient[nb[10]][t]<<2);
            int hi=rain[t]>>6; Bits low=sub[rain[t]&63];
            for(int b=hi;;b=(b-1)&hi){
                wc[t>>6][b] |= low & ok[d][b];
                if(!b) break;
            }
        }
        int dm=33;
        for(int b=0;b<64;b++){
            Bits plane[6]{};
            for(int w=0;w<32;w++){
                Bits carry=wc[w][b];
                for(int k=0;carry;k++){
                    assert(k<6);
                    Bits next=plane[k]&carry; plane[k]^=carry; carry=next;
                }
            }
            Bits group[64]; group[0]=~Bits(0);
            for(int k=0;k<6;k++) for(int i=0;i<(1<<k);i++){
                group[i+(1<<k)]=group[i]&plane[k];
                group[i]&=~plane[k];
            }
            Bits accounted=0;
            for(int i=0;i<=32;i++) if(group[i]){
                assert(!(accounted&group[i])); accounted|=group[i];
                hist[p][i]+=__builtin_popcountll(group[i]); dm=min(dm,i);
                if(i<ex[p].count){
                    int j=__builtin_ctzll(group[i]);
                    Example e; e.count=i; e.mark=64*b+j;
                    for(int k=0;k<12;k++){
                        if(k) e.key+=" ";
                        for(int l=0;l<3;l++) e.key+="0123456789a"[int(row[1+3*k+l])];
                    }
                    int check=0;
                    for(int w=0;w<32;w++) if((wc[w][b]>>j)&1){
                        e.words+=" "+words[w]; check++;
                    }
                    assert(check==i); ex[p]=e;
                }
            }
            assert(accounted==~Bits(0));
            if(group[1]) for(int w=0;w<32;w++) sole[p][w]+=__builtin_popcountll(group[1]&wc[w][b]);
        }
        diskmin[p][dm]++;
    }
    assert(in.eof() && in.gcount()==0);
    ofstream samples("examples.txt");
    for(int p=1;p<=3;p++){
        long long pairs=0, sumsole=0; int distinct=0;
        for(auto n:hist[p]) pairs+=n;
        for(auto n:sole[p]){sumsole+=n; distinct+=bool(n);}
        assert(pairs==4096LL*nd[p] && sumsole==hist[p][1]);
        cout<<"edges "<<p<<" disks "<<nd[p]<<" pairs "<<pairs<<" missing "<<hist[p][0]
            <<" singleton "<<sumsole<<" distinct sole words "<<distinct<<"\n";
        cout<<"pairs at counts 0..32:"; for(auto n:hist[p]) cout<<" "<<n;
        cout<<"\ndisk minima:"; for(int i=0;i<=32;i++) if(diskmin[p][i]) cout<<" "<<i<<":"<<diskmin[p][i];
        cout<<"\nexample: "<<ex[p].key<<"; mask "<<ex[p].mark<<"; survivors"<<ex[p].words<<endl;
        samples<<p<<" "<<ex[p].count<<" "<<ex[p].mark<<" "<<ex[p].key<<ex[p].words<<"\n";
    }
    assert(nd[1]==13266 && nd[2]==10549 && nd[3]==7084 && samples.good());
}
int main(){generate(); cover();}
'''

words = """01010232 01012023 01012032 01012323 01020132 01021032 01023032 01023132
01201232 01202132 01203132 01203232 01210202 01210203 01210232 01210302
01210303 01212032 01212302 01212303 01213032 01213202 01213203 01213232
01230102 01230103 01230202 01230203 01231202 01231203 01232102 01232103""".split()
with TemporaryDirectory(prefix="hubtest-") as tmp:
    work = Path(tmp)
    (work / "test.cpp").write_text(src)
    (work / "words.txt").write_text("\n".join(words))
    subprocess.run(["c++","-std=c++17","-O3","-march=native","test.cpp","-o","test"],
                   cwd=work, check=True)
    subprocess.run(["./test"], cwd=work, check=True, timeout=246)
    digest = hashlib.sha256((work / "disks.bin").read_bytes()).hexdigest()
    assert digest == "5b4d23dd36841eb7b25ffa5d20f47bb22f63a81019dac3f28ad243cb9086d72c"
    print("regenerated disk sha256:", digest)
    examples = (work / "examples.txt").read_text().splitlines()

from itertools import combinations
from pysat.solvers import Solver

for line in examples:
    fields = line.split()
    p, count, mask = map(int, fields[:3])
    raw = fields[3:15]
    L = [tuple(map(int,f)) for f in "019 089 126 167 179 236 345 356 789".split()]
    def right(s):
        x = int(s,16)
        return x if x<8 else x+2
    R = [tuple(map(right,f)) for f in raw]
    marked = [f for f in L if f not in [(0,8,9),(7,8,9)]] + [f for i,f in enumerate(R) if mask>>i&1]
    n = 13+len(marked)
    N = [set() for _ in range(n)]
    def edge(a,b):
        N[a].add(b); N[b].add(a)
    for f in L+R:
        for a,b in combinations(f,2):
            edge(a,b)
    for g,f in enumerate(marked,13):
        for a in f:
            edge(g,a)
    def lit(v,c):
        return 1+4*v+c
    cnf=[]
    for v in range(n):
        X=[lit(v,c) for c in range(4)]
        cnf.append(X)
        cnf.extend([-a,-b] for a,b in combinations(X,2))
        for S in combinations(range(4),min(len(N[v]),3)-1):
            cnf.append([lit(u,c) for u in sorted(N[v]) for c in range(4) if c not in S])
    projected=set()
    with Solver(name="g4", bootstrap_with=cnf) as solver:
        first=None
        labeled=0
        while solver.solve():
            model=set(solver.get_model())
            cols=[next(c for c in range(4) if lit(v,c) in model) for v in range(n)]
            assert all(len({cols[u] for u in N[v]})>=min(3,len(N[v])) for v in range(n))
            if first is None: first="".join(map(str,cols))
            seam=cols[:8]
            palette=list(dict.fromkeys(seam))
            projected.add("".join(str(palette.index(c)) for c in seam))
            solver.add_clause([-lit(v,c) for v,c in enumerate(seam)])
            labeled+=1
    assert projected==set(fields[15:]) and len(projected)==count
    print("raw final-neighborhood SAT, pattern",p,"labeled seam projections",labeled,
          "normalized",sorted(projected),"first full coloring",first,
          "marked right faces",[f for i,f in enumerate(raw) if mask>>i&1])
```
