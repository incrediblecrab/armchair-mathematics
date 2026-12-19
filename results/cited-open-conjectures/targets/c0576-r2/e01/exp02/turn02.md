```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import os, shutil, subprocess, tempfile

# Mark the two endpoints B,C of the missing edge separately; quotient only
# by swaps within legs and permutations of the other (O) legs.
def experiment(n, amax, tmp):
    N = 2*n
    O = (1<<N)-1
    def mask(s): return sum(1<<i for i in s)
    def bits(s): return [i for i in range(N) if s>>i&1]
    def key(s):
        return tuple(sorted(('B' if j==n-2 else 'C' if j==n-1 else 'O',
                             ((s>>(2*j))&3).bit_count())
                            for j in range(n) if (s>>(2*j))&3))
    L = [mask(p) for p in combinations(range(N),2)]
    H4 = [3<<(2*i) | 3<<(2*j) for i,j in combinations(range(n),2)
          if (i,j)!=(n-2,n-1)]
    H = H4 + [s for q in combinations(range(N),3) if
              not any((s:=mask(q))&h==s for h in H4)]
    ks = sorted(set(map(key,L))) + sorted(set(map(key,H)))
    ix = {s:ks.index(key(s)) for s in L+H}
    m = len(set(map(key,L))); k = len(ks)
    reps = [next(s for s in L+H if ix[s]==i) for i in range(k)]
    mult = [sum(ix[s]==i for s in L+H) for i in range(k)]
    def vec(ids):
        c = Counter(ids)
        return tuple(c[i] for i in range(k))
    # Integral dual packings for the empty flag and single-atom flags.
    # These are NECESSARY, not assumed sufficient for the fractional covers.
    pack = set()
    for p in [0,1,1<<(N-4),1<<(N-2)]:
        blocks = [(s^p, 1<<(4*ix[s])) for s in L+H if s&p==p]
        if not p: blocks += [(1<<j,0) for j in range(N)]
        bybit = [[(s,v) for s,v in blocks if s>>j&1] for j in range(N)]
        @lru_cache(None)
        def dp(rem):
            if not rem: return {0}
            j = (rem&-rem).bit_length()-1
            return {v+t for s,v in bybit[j] if s&rem==s
                    for t in dp(rem^s)}
        pack.update(dp(O^p))
        dp.cache_clear()
    rows = {tuple((w>>(4*i))&15 for i in range(k)) for w in pack}
    # Prefix versions enable early pruning (all heights nonnegative).
    rows |= {r[:j]+(0,)*(k-j) for r in list(rows) for j in range(1,k)}
    for l in reps[:m]:
        hs = [h for h in H if h&l==l]
        row = list(vec(ix[h] for h in hs))
        row[ix[l]] = 1-len(hs)
        rows.add(tuple(row))
    # z(T) >= every incident star sum (singleton -> T) and every
    # disjoint pair sum (empty -> T); enough locally for 3/4-point T.
    lower = []
    for h in reps[m:]:
        ls = [l for l in L if h&l==l]
        v = {vec(ix[l] for l in ls if l>>j&1) for j in bits(h)}
        v.update(vec([ix[l],ix[u]]) for l,u in combinations(ls,2) if not l&u)
        lower.append(sorted(v))
    # At each variable discard bounds dominated by another with the same
    # coefficient there. This is purely integer componentwise dominance.
    bounds = []
    for j in range(k):
        rr = [r for r in rows if r[j]>0 and not any(r[j+1:])]
        rr.sort(key=sum, reverse=True)
        keep = []
        for r in rr:
            if not any(t[j]==r[j] and all(x>=y for x,y in zip(t[:j],r[:j]))
                       for t in keep): keep.append(r)
        bounds.append(keep)
    inc = [[ix[l] for l in L if l&h==l] for h in reps[m:]]
    def init(x):
        if isinstance(x,(list,tuple)): return '{'+','.join(map(init,x))+'}'
        return str(x)
    src = r'''
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
using Z=long long;
const int m=MVAL,k=KVAL;
const vector<int> mult=MULT;
const vector<vector<vector<int>>> bound=BOUNDS,low=LOW;
const vector<vector<int>> inc=INC;
int x[k],a; Z big,zeroes,neg,mn; vector<int> ex; Z exv;
Z c2(Z b){return b*(b-1)/2;} Z c3(Z b){return b*(b-1)*(b-2)/6;}
void leaf(){
 Z q=c3(a-1),v=Z(a)*a*a;
 for(int i=0;i<m;i++){
  Z b=x[i]; q-=mult[i]*(c3(b)+(a-1-b)*c2(b));
  v-=mult[i]*(3*a*b*b-2*b*b*b);
 }
 for(int j=m;j<k;j++){
  Z t=x[j],f=c3(t),g=t*t*t;
  for(int i:inc[j-m]){
   Z b=x[i]; f-=c3(b)+(t-b)*c2(b); g-=3*t*b*b-2*b*b*b;
  }
  q-=mult[j]*f;v-=mult[j]*g;
 }
 if(v<=0)return;
 big++;zeroes+=q==0;neg+=q<0;
 if(q<mn){mn=q;ex.assign(x,x+k);exv=v;}
}
void rec(int j){
 if(j==k){leaf();return;}
 int l=0,u=a;
 if(j>=m)for(auto &r:low[j-m]){
  int s=0;for(int i=0;i<m;i++)s+=x[i]*r[i];l=max(l,s);
 }
 for(auto &r:bound[j]){
  int s=a;for(int i=0;i<j;i++)s-=x[i]*r[i];
  if(s<l*r[j])return;u=min(u,s/r[j]);
 }
 for(x[j]=l;x[j]<=u;x[j]++)rec(j+1);
}
int main(){for(a=1;a<=AMAX;a++){
 big=zeroes=neg=0;mn=999999;rec(0);
 cout<<"a="<<a<<" relaxed big/zero/neg "<<big<<" "<<zeroes<<" "<<neg
     <<" minQ="<<mn;
 if(neg){cout<<" V="<<exv<<" heights:";for(int h:ex)cout<<" "<<h;}
 cout<<endl;
}}
'''
    for name,val in [('MVAL',m),('KVAL',k),('MULT',mult),('BOUNDS',bounds),
                     ('LOW',lower),('INC',inc),('AMAX',amax)]:
        src=src.replace(name,init(val))
    path=os.path.join(tmp,'scan.cpp')
    with open(path,'w') as f: f.write(src)
    exe=os.path.join(tmp,'scan')
    subprocess.run([shutil.which('g++') or 'clang++','-std=c++17','-O2',path,'-o',exe],check=True)
    print("legs",n,"orbits",[''.join(s+str(t) for s,t in key_) for key_ in ks],
          "multiplicities",mult,flush=True)
    subprocess.run([exe],check=True)

with tempfile.TemporaryDirectory() as tmp:
    for n,amax in [(4,9),(5,7),(6,6)]: experiment(n,amax,tmp)
```
