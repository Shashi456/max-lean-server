class LeanError(Exception):
    pass


class ReplError(Exception):
    pass


class StaleWorkerFrameError(ReplError):
    pass


class NoAvailableReplError(Exception):
    pass
