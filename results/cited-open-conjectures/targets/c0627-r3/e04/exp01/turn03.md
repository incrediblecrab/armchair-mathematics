```python
import itertools, math, shutil, subprocess, tempfile
from pathlib import Path

reps = [
    (945,  (3,5,6,7,9)),
    (8190, (3,5,6,9,10)),
    (672,  (15,17,18,20,24)),
    (21,   (3,5,9,17,33)),
    (35,   (14,22,26,28,33)),
    (1260, (15,22,26,28,33)),
    (1995, (3,5,9,30,33)),
    (1680, (15,23,27,33,34)),
]
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint64_t;
using State=array<U,32>;
int pc(U x){return __builtin_popcountll(x);}
U bit(int i){return U(1)<<i;}
struct Test{U holes; int a; array<U,64> agree;};
int H[12], xs[4096], rows[64], chosen[6], nfails;
U layer[13], side[64][2];
vector<Test> tests;
long long alive[7], pruned[7];
int direct_count(const int *basis){
    // Independent meet-in-the-middle count of multiplicity vectors modulo 4.
    static int hist[19][4096];
    for(auto &v:hist)fill(v,v+4096,0);
    int n=0;
    for(int half=0;half<2;half++)for(int w=0;w<4096;w++){
        int s[6]={},len=0;
        for(int i=0;i<6;i++){
            int t=(w>>(2*i))&3; len+=t;
            for(int j=0;j<6;j++)s[j]+=t*((rows[basis[j]]>>(6*half+i))&1);
        }
        int key=0;
        for(int j=0;j<6;j++)key|=((half?4-(s[j]&3):s[j])&3)<<(2*j);
        if(!half)hist[len][key]++;
        else if(24-len<=18)n+=hist[24-len][key];
    }
    return n;
}
int via_masks(const int *basis){
    int n=0;
    for(int a=0;a<4096;a++)if(!(pc(a)&1) && xs[a]==0){
        int want=0;
        for(int j=0;j<6;j++){
            int row=rows[basis[j]];
            want|=(((pc(a&row)/2)+pc(row))&1)<<j;
        }
        for(int c=0;c<4096;c++)if(2*pc(c)==pc(a)){
            int got=0;
            for(int j=0;j<6;j++)got|=(pc(c&rows[basis[j]])&1)<<j;
            n+=(got==want);
        }
    }
    return n;
}
void dfs(int dep,int lo,U span,const State &st){
    alive[dep]++;
    if(dep==6){
        nfails++;
        if(nfails<=4){
            assert(direct_count(chosen)==0);
            printf(" d4_failure_rows=");
            for(int j:chosen)printf("%d,",j);
            puts("");
        }
        return;
    }
    for(int l=lo;l<=64-(6-dep);l++)if(!(span&bit(l))){
        State next;
        bool ok=true;
        for(int j=0;j<(int)tests.size();j++){
            next[j]=st[j]&tests[j].agree[l];
            if(!next[j]){ok=false;break;}
        }
        if(!ok){pruned[dep+1]++; continue;}
        U extended=span;
        for(U z=span;z;z&=z-1)extended|=bit(__builtin_ctzll(z)^l);
        chosen[dep]=l;
        dfs(dep+1,l+1,extended,next);
    }
}
int main(){
    for(int l=1;l<64;l++)for(int y=0;y<64;y++)side[l][pc(l&y)&1]|=bit(y);
    while(scanf("%d",&H[7])==1){
        H[0]=0;for(int i=1;i<=6;i++)H[i]=1<<(i-1);
        for(int i=8;i<12;i++)if(scanf("%d",&H[i])!=1)return 1;
        fill(layer,layer+13,0);fill(rows,rows+64,0);
        for(int b=0;b<4096;b++){
            if(b)xs[b]=xs[b&(b-1)]^H[__builtin_ctz(b)];
            layer[pc(b)]|=bit(xs[b]);
        }
        for(int l=1;l<64;l++)for(int i=0;i<12;i++)
            rows[l]|=(pc(l&H[i])&1)<<i;
        tests.clear();
        // x_i=a_i+2(1-c_i); sum x=24 iff |c|=|a|/2. For every
        // basis row l, y=XOR(c) must satisfy
        // l.y = |row_l| + |row_l INTERSECT a|/2  mod 2.
        // On a complete basis this specifies exactly one y for each a.
        for(int a=0;a<4096;a++)if(!(pc(a)&1) && xs[a]==0){
            Test t{};t.a=a;t.holes=~layer[pc(a)/2];
            for(int l=1;l<64;l++){
                assert(!(pc(a&rows[l])&1));
                t.agree[l]=side[l][(pc(rows[l])+pc(a&rows[l])/2)&1];
            }
            tests.push_back(t);
        }
        assert(tests.size()==32);
        sort(tests.begin(),tests.end(),[](auto &s,auto &t){
            return pc(s.holes)<pc(t.holes);
        });
        State st;
        for(int j=0;j<32;j++)st[j]=tests[j].holes;
        fill(alive,alive+7,0);fill(pruned,pruned+7,0);nfails=0;
        dfs(0,1,1,st);
        int b1[]={1,2,4,8,16,32},b2[]={3,6,12,24,48,32};
        int n1=direct_count(b1),n2=direct_count(b2);
        assert(n1==via_masks(b1) && n2==via_masks(b2));
        printf("extras=");
        for(int i=7;i<12;i++)printf("%d,",H[i]);
        printf(" xor=%d d4_failing_bases=%d live_prefixes=",xs[4095],nfails);
        for(auto n:alive)printf("%lld,",n);
        printf(" direct_count_controls=%d,%d\n",n1,n2);fflush(stdout);
    }
}
"""
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/"rows.cpp").write_text(src)
    subprocess.run([cc,"-std=c++17","-O3",str(p/"rows.cpp"),"-o",str(p/"rows")],check=True)
    subprocess.run([str(p/"rows")],input="".join(" ".join(map(str,h))+"\n" for _,h in reps),
                   text=True,check=True,timeout=265)

gl = math.prod(64-2**i for i in range(6))
def independent(points):
    v = [0]*6
    for z in points[1:]:
        z ^= points[0]
        while z:
            k = z.bit_length()-1
            if not v[k]:
                v[k]=z
                break
            z ^= v[k]
        else:
            return False
    return True
residual_sizes = []
for presentations,extras in reps:
    h = (0,1,2,4,8,16,32)+extras
    frames = math.factorial(7)*sum(independent(t) for t in itertools.combinations(h,7))
    n, rem = divmod(64*gl*presentations,frames)
    assert rem==0
    residual_sizes.append(n)
total = math.comb(64,12)
d2 = (total+63*math.comb(32,6))//64
print("unordered independent row bases per residual:",gl//math.factorial(6))
print("labelled supports in eight residual orbits:",residual_sizes,"sum",sum(residual_sizes))
print("all labelled supports:",total,"d=2 successes:",d2,"d=2 failures:",total-d2)
```
