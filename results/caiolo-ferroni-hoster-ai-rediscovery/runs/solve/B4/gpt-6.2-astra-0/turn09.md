```python
import subprocess,tempfile,pathlib
s=r'''
#include <bits/stdc++.h>
using namespace std;
struct State {unsigned long long S; int last,down; bool operator==(const State &x)const{return S==x.S&&last==x.last&&down==x.down;}};
struct Hash {size_t operator()(const State &s)const{return (s.S*0x9e3779b97f4a7c15ULL) ^ (s.last*59+s.down);}};
int main(){ios::sync_with_stdio(false);int n;while(cin>>n){vector<int>p(n);for(int &x:p)cin>>x;
using D=unordered_map<State, array<long double,18>,Hash>;D dp,ndp;dp[{0,-1,0}][0]=1;
int t=0;for(;t<n;t++){ndp.clear();for(const auto &[z,a]:dp){for(int j=0;j<n;j++){auto b=1ULL<<j;if(z.S&b)continue;if(p[j]>=0&&!(z.S&(1ULL<<p[j])))continue;
int d=(z.last>j);if(d&&(t==1||z.down))continue;
auto &v=ndp[{z.S|b,j,d}];for(int i=0;i<=(t/2);++i)v[i+d]+=a[i];}}
dp.swap(ndp);if(dp.size()>28000)break;}
if(t<n){cout<<"skip"<<endl;continue;}array<long double,18> a{};for(auto &[z,b]:dp)for(int i=0;i<18;i++)a[i]+=b[i];for(int i=0;i<=(n-1)/2;i++)cout<<setprecision(18)<<a[i]<<" ";cout<<endl;}}
'''
with tempfile.TemporaryDirectory() as d:
 f=pathlib.Path(d)/'p.cpp';f.write_text(s);exe=str(f.with_suffix(''))
 subprocess.run(['g++','-std=c++17','-O3',str(f),'-o',exe],check=True)
 import numpy as np,random,time
 pipe=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
 rng=random.Random(67);end=time.monotonic()+80;best=(1e10,None);ns=0
 while time.monotonic()<end:
  n=rng.randrange(9,33);p=[-1];leaves={0}
  for j in range(1,n):
   if len(leaves)>=rng.choice([3,4,5,6]):u=rng.choice(sorted(leaves))
   else:u=rng.choice([-1]+list(range(j)))
   leaves.discard(u);leaves.add(j);p.append(u)
  pipe.stdin.write(' '.join(map(str,[n]+p))+'\n');pipe.stdin.flush()
  res=pipe.stdout.readline().strip()
  if res=='skip':continue
  ns+=1;g=np.trim_zeros(np.array(list(map(float,res.split()))),'b');w=np.sort_complex(np.roots(g[::-1]))
  if any(abs(x.imag/x)>1e-4 for x in w):print('CANDIDATE',p,g,w,flush=True);break
  if len(w)>1:
   u=min(abs(x/y-1) for x,y in zip(w,w[1:]))
   if u<best[0]:best=(u,(p,g,w))
 print(ns,best);pipe.terminate()
```
