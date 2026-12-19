```python
from pathlib import Path
from tempfile import TemporaryDirectory
from math import comb
import hashlib, shutil, subprocess

# Independently check the two-translate premise of the moment screen.
# For d=|C\(C+s)| and 0<k<d, a spoiled matching edge requires a translate
# consisting of the full common core, k left points and d-k right points.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
U bit(int i){return U(1)<<i;}
const U F=bit(35)-1;
int pc(U x){return __builtin_popcountll(x);}
U rot(U x,int s,int n=35){return ((x<<s)&(bit(n)-1))|(x>>(n-s));}
int choose_[36][36];
set<U> raw;
vector<U> opts[7][3];
int countb[36],pairsb[36],hardb[36],periodb[36];

void emit(int g,int j,U x,int d){
    if(j==g){
        int b=pc(x);
        if(d && 8<=b && b<=25)raw.insert(x);
        return;
    }
    for(int k=0;k<=2-d;k++)for(U w:opts[j][k])emit(g,j+1,x|w,d+k);
}
void lowdistance(int g){
    int L=35/g;
    for(int j=0;j<g;j++)for(int k=0;k<3;k++)opts[j][k].clear();
    vector<U> words{0,bit(L)-1};
    for(int a=0;a<L;a++)for(int b=a+1;b<L;b++){
        U x=bit(b)-bit(a);
        words.push_back(x);words.push_back((bit(L)-1)^x);
        for(int c=b+1;c<L;c++)for(int d=c+1;d<L;d++){
            U z=x|(bit(d)-bit(c));
            words.push_back(z);words.push_back((bit(L)-1)^z);
        }
    }
    for(U v:words){
        int k=pc(v&~rot(v,1,L));assert(k<=2);
        for(int j=0;j<g;j++){
            U w=0;
            for(int i=0;i<L;i++)if(v&bit(i))w|=bit(j+g*i);
            opts[j][k].push_back(w);
        }
    }
    emit(g,0,0,0);
}
bool aug(int i,const vector<U>& adj,vector<int>& match,U& seen){
    for(U q=adj[i]&~seen;q;q&=q-1){
        int j=__builtin_ctzll(q);
        if(seen&bit(j))continue;
        seen|=bit(j);
        if(match[j]<0 || aug(match[j],adj,match,seen)){match[j]=i;return true;}
    }
    return false;
}
void verify(U B){
    int b=pc(B);countb[b]++;
    U C=F^B;
    vector<U> tr;
    for(int i=0;i<35;i++)tr.push_back(rot(C,i));
    sort(tr.begin(),tr.end());tr.erase(unique(tr.begin(),tr.end()),tr.end());
    if(tr.size()!=35)periodb[b]++;
    for(int s=1;s<=17;s++){
        pairsb[b]++;
        U E=rot(C,s),K=C&E,X=C&~E,Y=E&~C;
        int d=pc(X);assert(pc(Y)==d);
        vector<int> spoiled(d+1);
        for(U Z:tr)if((Z&K)==K && !(Z&~(C|E)))spoiled[pc(Z&X)]++;
        for(int k=1;k<d;k++){
            int n=choose_[d][k];
            if(spoiled[k]<n)continue; // K_{n,n} has n edge-disjoint perfect matchings
            hardb[b]++;assert(n<=33);
            vector<U> left,right;
            for(U q=X;q;q=(q-1)&X)if(pc(q)==k)left.push_back(q);
            for(U q=Y;q;q=(q-1)&Y)if(pc(q)==d-k)right.push_back(q);
            assert(int(left.size())==n && int(right.size())==n);
            vector<U> adj(n);vector<int> match(n,-1);
            for(int i=0;i<n;i++)for(int j=0;j<n;j++)
                if(!binary_search(tr.begin(),tr.end(),K|left[i]|right[j]))adj[i]|=bit(j);
            for(int i=0;i<n;i++){U seen=0;assert(aug(i,adj,match,seen));}
        }
        // d=0 gives one star. For d>0, the remaining full left petal
        // matches the full right petal: with complementary cores their
        // union has |C|+d points, more than any covering translate.
    }
}
int main(){
    for(int n=0;n<35;n++){
        choose_[n][0]=choose_[n][n]=1;
        for(int k=1;k<n;k++)choose_[n][k]=choose_[n-1][k-1]+choose_[n-1][k];
    }
    // A unit sends any nonzero shift to its gcd with 35. Along its cycles
    // distance is the total number of runs in nonconstant binary cycles.
    for(int g:{1,5,7})lowdistance(g);
    printf("Generated labeled masks with distance 1 or 2 at shift 1, 5 or 7: %zu\n",raw.size());
    while(!raw.empty()){
        U B=*raw.begin();verify(B);
        for(int a=1;a<35;a++)if(gcd(a,35)==1){
            U z=0;
            for(int i=0;i<35;i++)if(B&bit(i))z|=bit((i*a)%35);
            for(int s=0;s<35;s++)raw.erase(rot(z,s));
        }
    }
    for(int b=8;b<=25;b++)
        printf("ROW %d %d %d %d %d\n",b,countb[b],pairsb[b],hardb[b],periodb[b]);
}
'''
# In this audit only d<=17 is needed; avoid overflow in unused Pascal entries.
src = src.replace("n<35;n++","n<=17;n++")
with TemporaryDirectory(dir=".") as tmp:
    exe = Path(tmp).resolve()/"two"
    cc = next(shutil.which(x) for x in ("c++","g++","clang++") if shutil.which(x))
    subprocess.run([cc,"-std=c++17","-O3","-march=native","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    s=subprocess.check_output([str(exe)],text=True)
    print("ROW b low-distance-affine-classes shift-pairs exact-matching-fallbacks periodic-classes")
    print(s,end="")
    rows=[list(map(int,line.split()[1:])) for line in s.splitlines() if line.startswith("ROW ")]
    assert len(rows)==18
    print("Totals:",[sum(row[j] for row in rows) for j in range(1,5)])

# For all remaining classes every positive shift distance is >=3.
# A spoiled interior edge then has k,d-k>=3; there are at most 33 spoilers.
exceptional=[(d,k) for d in range(1,18) for k in range(1,d)
             if min(k,d-k)>=3 and comb(d,k)<=33]
assert exceptional==[(6,3)]
# Its 20 distinct spoilers require 20 shifts of distance 3. Every shift
# is a difference of two of those 20 (20+20>35), so has distance <=6.
upper=20*3+14*6
lower=min(b*(35-b) for b in range(8,26))
assert upper<lower
print("Only possible exceptional layer:",exceptional,
      "distance-sum upper:",upper,"actual distance-sum at least:",lower)
print("Two-translate premise verified for b=8..25, including periodic C.")
```
