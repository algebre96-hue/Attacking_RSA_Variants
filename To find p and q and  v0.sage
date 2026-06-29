from sympy import isprime, nextprime
from sympy.ntheory import sqrt_mod
import random

def v2(n):
    """2-adic valuation"""
    n = abs(n)
    l = 0
    while n % 2 == 0 and n != 0:
        n //= 2
        l += 1
    return l

ell=20
def generate_prime_pair(bit_size=141, divisor=2**ell, max_iter=100000):
    p = nextprime(random.getrandbits(bit_size))
    
    k = 1
    for _ in range(max_iter):
        q = p + k * divisor
        if isprime(q):
            return p, q
        k += 1
    
    raise ValueError("No prime q found")

# Generate primes
p, q = generate_prime_pair()

print("p =", p)
print("q =", q)

# Compute N
N = p * q

# Compute d = p - q
d = p - q

# 2-adic valuation
l = v2(d)
u = d >> l

print("l =", l)
print("u =", u)  # p-q=2^l*u

# Solve x^2 ≡ N mod 2^l for finding v0
try:
    solutions = sqrt_mod(N, 2**l, all_roots=True)
    print("v0 is among the Solutions of x^2 ≡ N mod 2^l:")
    print(solutions)
except ValueError:
    print("No solution exists modulo 2^l")




