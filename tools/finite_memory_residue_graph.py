import math, sys
def Bk(x):
    y=9*x-1;k=0
    while y%2==0:y//=2;k+=1
    m=y+1;l=0
    while m%2==0:m//=2;l+=1
    return m,k,l
def g(k,l): return math.log2((27+2**k)/(3*2**(k+l)))
def karp(n,edges):
    NEG=-1e18
    D=[[NEG]*n for _ in range(n+1)]
    for v in range(n): D[0][v]=0.0
    for j in range(1,n+1):
        Dj=D[j];Dp=D[j-1]
        for (u,v,w) in edges:
            if Dp[u]>NEG/2 and Dp[u]+w>Dj[v]: Dj[v]=Dp[u]+w
    best=NEG
    for v in range(n):
        if D[n][v]<NEG/2: continue
        m=min((D[n][v]-D[j][v])/(n-j) for j in range(n) if D[j][v]>NEG/2)
        best=max(best,m)
    return best
print("M | odd residues | edges | max cycle mean of v10 cost  (lower bounds from x < 2^(M+6))")
for M in range(3,11):
    mod=2**M; idx={r:i for i,r in enumerate(range(1,mod,2))}; E={}
    for x in range(1,2**(M+6),2):
        y,k,l=Bk(x); key=(idx[x%mod],idx[y%mod]); w=g(k,l)
        if key not in E or w>E[key]: E[key]=w
    edges=[(u,v,w) for (u,v),w in E.items()]
    print(M,len(idx),len(edges),round(karp(len(idx),edges),4)); sys.stdout.flush()
print("E-loop cost log2(29/12) =",round(math.log2(29/12),4)," F-loop cost log2(29/24) =",round(math.log2(29/24),4))
