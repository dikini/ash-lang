import sys


def resume(next_candidate, filters, active):
    while True:
        candidate = next_candidate[0]
        next_candidate[0] += 1
        stage = 0
        while stage < active and candidate % filters[stage] != 0:
            stage += 1
        if stage == active:
            return candidate


def main(count):
    filters = [0] * count
    next_candidate = [2]
    for active in range(count):
        prime = resume(next_candidate, filters, active)
        print(prime)
        filters[active] = prime


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("expected a prime count")
    count = int(sys.argv[1])
    if not 1 <= count <= 4000:
        raise SystemExit("prime count must be between 1 and 4000")
    main(count)
