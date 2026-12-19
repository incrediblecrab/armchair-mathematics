```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import os, shutil, subprocess, tempfile

# Enumerate complete allowable sweeps of the 10-site quotient through a
# doubled anchor. The first event is the ordinary plane. Track which two
# quotient sites are double fibers. K caps the size of every affine-plane
# component, not the number of colors on a projective line.
N = 10
hp = list(combinations(range(N), 2))
caps = (4, 5, 9)  # 9 is unrestricted, since every plane normal has >=4 levels

@lru_cache(None)
def paired_sweep(state):
    moves = [(r, i) for r, v in enumerate(state) for i in range(len(v)-1)
             if v[i] < v[i+1]]
    if not moves:
        return True
    for (r, i), (s, j) in combinations(moves, 2):
        if r == s and j == i+1:
            continue
        t = list(state)
        for k, a in ((r, i), (s, j)):
            v = list(t[k])
            v[a], v[a+1] = v[a+1], v[a]
            t[k] = tuple(v)
        if paired_sweep(tuple(sorted(t))):
            return True
    return False

def blocks(mask):
    l = 0
    for i in range(N):
        if not (mask >> i & 1):
            yield range(l, i+1)
            l = i+1

allowed = [[0]*512 for _ in caps]
for m in range(512):
    if m.bit_count() not in (2, 4, 6):
        continue
    for h, ij in enumerate(hp):
        rows = [tuple(1 + (i in ij) for i in b) for b in blocks(m)]
        edges = sum(sum(w[i]*w[j] for i,j in combinations(range(len(w)),2))
                    for w in rows)
        if edges % 2:
            continue
        state = tuple(sorted(tuple(i for i,s in enumerate(w) for _ in range(s))
                             for w in rows if len(w)>1))
        if paired_sweep(state):
            for a,K in enumerate(caps):
                if max(map(sum,rows)) <= K:
                    allowed[a][m] |= 1 << h

# A bit in F[p] says that an entire sweep can finish from permutation p,
# with the two heavy fibers in the indicated CURRENT positions. A block
# reversal increases lexicographic rank, so one reverse pass suffices.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using P=array<int,10>;
int fac[11], idx[10][10], rv[512][10];
U backmap[512][6][256], allowm[512];
int rankp(const P &p){
    int seen=0,r=0;
    for(int i=0;i<9;i++){
        int x=p[i];
        r+=(x-__builtin_popcount(seen & ((1<<x)-1)))*fac[9-i];
        seen |= 1<<x;
    }
    return r;
}
int main(){
    fac[0]=1; for(int i=1;i<=10;i++) fac[i]=i*fac[i-1];
    int nb=0;
    for(int i=0;i<10;i++)for(int j=i+1;j<10;j++)
        idx[i][j]=idx[j][i]=nb++;
    for(int m=0;m<512;m++){
        for(int l=0;l<10;){
            int r=l;while(m&(1<<r))r++;
            for(int i=l;i<=r;i++)rv[m][i]=l+r-i;
            l=r+1;
        }
        for(int i=0;i<10;i++)for(int j=i+1;j<10;j++){
            int b=idx[i][j], k=idx[rv[m][i]][rv[m][j]];
            backmap[m][b/8][1<<(b%8)]=U(1)<<k;
        }
        for(int k=0;k<6;k++)for(int x=1;x<256;x++)
            if(x&(x-1))backmap[m][k][x]=backmap[m][k][x&(x-1)]|backmap[m][k][x&-x];
    }
    int K;
    while(cin>>K){
        for(U &a:allowm)cin>>a;
        vector<int> moves[512];
        for(int a=0;a<512;a++)for(int m=a;m;m=(m-1)&a)
            if(allowm[m])moves[a].push_back(m);
        vector<U> f(fac[10]);
        constexpr U all=(U(1)<<45)-1;
        P p={9,8,7,6,5,4,3,2,1,0};
        f.back()=all;
        long long viable=1;
        for(int r=fac[10]-2;r>=0;r--){
            prev_permutation(p.begin(),p.end());
            int a=0; for(int i=0;i<9;i++)a|=(p[i]<p[i+1])<<i;
            U acc=0;
            for(int m:moves[a]){
                if(!(allowm[m]&~acc))continue;
                P q;
                for(int i=0;i<10;i++)q[i]=p[rv[m][i]];
                U t=f[rankp(q)];
                if(!t)continue;
                U b=0;
                for(int j=0;j<6;j++,t>>=8)b|=backmap[m][j][t&255];
                acc|=b&allowm[m];
                if(acc==all)break;
            }
            f[r]=acc;
            viable+=(acc!=0);
        }
        cout<<"K "<<K<<" viable-permutations "<<viable<<"\n";
        // For each pair of ordinary adjacent swaps print the heavy masks
        // surviving when these swaps are prescribed as the first event.
        for(int i=0;i<9;i++)for(int j=i+2;j<9;j++){
            int m=(1<<i)|(1<<j);
            P q; for(int k=0;k<10;k++)q[k]=rv[m][k];
            cout<<m<<" "<<f[rankp(q)]<<"\n";
        }
    }
}
'''
compiler = shutil.which('g++') or shutil.which('clang++')
assert compiler, "native C++ compiler required for the 10! state pass"
with tempfile.TemporaryDirectory() as td:
    path = os.path.join(td, 'sweep.cpp')
    with open(path,'w') as f:
        f.write(src)
    exe = os.path.join(td,'sweep')
    subprocess.run([compiler,'-std=c++17','-O3',path,'-o',exe],check=True)
    data = '\n'.join(str(K)+' '+' '.join(map(str, masks))
                     for K,masks in zip(caps,allowed))
    out = subprocess.run([exe], input=data, text=True, capture_output=True, check=True)

answers = {}
for line in out.stdout.splitlines():
    a = line.split()
    if a[0]=='K':
        K=int(a[1]); answers[K]={}
        print(line)
    else:
        mask, bits = map(int,a)
        answers[K][mask] = bits

def query(word, d, K):
    # At a d layer there is one double quotient site; at the other
    # anchor color there are two single sites which swap in event zero.
    i=m=0
    heavies=[]
    for c in word:
        if c==d:
            heavies.append(i)
        elif c!='s':
            m |= 1<<i
            i+=1
        i+=1
    assert i==10
    return bool(answers[K][m] & (1<<hp.index(tuple(heavies))))

words=sorted(set(permutations('aabbssss')))
assert len(words)==420
for K in caps:
    stats=Counter()
    joint=[]
    for w in words:
        a,b=query(w,'a',K),query(w,'b',K)
        stats[int(a)+int(b)]+=1
        if a and b:
            joint.append(''.join(w))
    print("K",K,"anchor height orders by number of individually viable pencils:",
          sorted(stats.items()))
    print("Joint survivors up to reversal and color interchange:",
          len({min(v, v[::-1], v.translate(str.maketrans('ab','ba')),
                   v[::-1].translate(str.maketrans('ab','ba'))) for v in joint}))
    print("First joint survivor:",joint[:1])
```
